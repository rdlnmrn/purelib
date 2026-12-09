module

public import TestPurelib.Curves.Superelliptic.Inputs
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.ChartDomains
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.CapFrame
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
public import Purelib.Curves.Superelliptic.Branches.Closure.Compact
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Preparation
public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Power.Gaussian

/-! # The retained paid frame and contact banks of the three-sheet quartic

The other quartic regressions use this same original frame, branch caps,
infinity disk and fine-mesh contact preparations.
-/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars
open Caps.FrameAttachment.Perimeter
open PuncturedFaces.CellMeshes.Refinement
open BoundaryGrid.SourcePayments.Radial
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open TestPurelib.Curves.Superelliptic.Inputs (quarticCurve)

/-- The original fixture's displayed polynomial degree. -/
public theorem quarticDegree : quarticCurve.toCurve.polynomial.natDegree = 4 :=
  Purelib.Polynomial.Power.Gaussian.rootPolynomial_degree 1 ⟨4, by decide⟩

/-- The retained branch chart preparation needs the actual higher-degree branch. -/
public theorem higher : 1 < quarticCurve.toCurve.polynomial.natDegree :=
  Eq.mpr (congrArg (fun degree : Nat => 1 < degree) quarticDegree) (by decide)

/-- Prepare the original saved quartic infinity roots once. -/
@[expose] public def products := RootProducts.ofCurve quarticCurve.toCurve

/-- The component charts consume that same quartic root bank. -/
@[expose] public def charts := RootProducts.ComponentCoordinates.ofProducts products

/-- The complete fixed coefficient vector of the existing quartic fixture. -/
@[expose] public def coefficients : GaussianVector quarticCurve.toCurve.differentialDimension := vectorOfFn (fun _ => 1)

/-- The retained ordered row family on the original fixture's coefficients. -/
@[expose] public def rows := quarticCurve.toCurve.prepareRowPolynomials coefficients

/-- The original quartic charts retain their reciprocal preparation. -/
@[expose] public def reciprocal : ReciprocalPreparation charts rows 3 := prepareReciprocals charts rows 3

/-- The original branch neighborhoods of the fixed quartic. -/
@[expose] public def neighborhoods := quarticCurve.toCurve.branchNeighborhoods

/-- The production constructor pairs the original paid frame with its identical chart domains. -/
@[expose] public def frame := prepareChartOrbitFrame quarticCurve (0 : Fin 3) products charts rows 3 reciprocal
  neighborhoods higher 7 11

/-- The source owner supplied by the same retained production orbit frame. -/
@[expose] public def frameOwner := OrbitFrameAnchor.frame quarticCurve (0 : Fin 3) products charts rows 3 reciprocal
  neighborhoods higher 7 11 frame.1

/-- The production assembly retains actual branch caps, the fine perimeter, and the original paid source words. -/
@[expose] public def capped := prepareChartOrbitCapFrame frame.1 frame.2.2.val frame.2.2.property 7 3
  (1 : Rational) (by decide)

/-- Read the original fine return and signed words from the actual capped frame. -/
@[expose] public def perimeter := capped.attachment.preparePerimeter

/-- Attach one original disk fan per retained component of the exact quartic boundary. -/
@[expose] public def closed : perimeter.Closure := perimeter.prepareClosure

/-- The two owner types used by the chart realization's exact dependent identity. -/
public abbrev FrameOwner := (source : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing source

/-- The original framed mesh and its retained realized vertex data. -/
public abbrev Ordinary := (owner : FrameOwner) ×
  (meshes : BoundaryGrid.Meshes owner.2) × BoundaryGrid.Realized meshes

/-- Retain the exact framed ordinary mesh when comparing chart realizations. -/
@[expose] public def meshOwner (ordinary : Ordinary) : (owner : FrameOwner) × BoundaryGrid.Meshes owner.2 :=
  ⟨ordinary.1, ordinary.2.1⟩

/-- The paid frame and chart realization retain the same original ordinary mesh. -/
public theorem sameOwner :
    (⟨⟨frameOwner.1.source, frameOwner.1.framed⟩, frameOwner.1.meshes⟩ :
      (owner : FrameOwner) × BoundaryGrid.Meshes owner.2) =
      ⟨⟨frame.2.1, frame.2.2.val.val⟩,
        (BoundaryGrid.chartRealization frameOwner.1 frame.2.2.val frame.2.2.property).1⟩ :=
  congrArg meshOwner (BoundaryGrid.chartRealization_owner_eq frameOwner.1 frame.2.2.val frame.2.2.property)

/-- The original framed ordinary mesh retained by the quartic orbit frame. -/
@[expose] public def ordinary := BoundaryGrid.chartRealization frameOwner.1 frame.2.2.val frame.2.2.property

/-- The saved common fine refinement of the original quartic collars. -/
@[expose] public def fineRefinement := capped.1.1.2.1.2.val

/-- The actual fine ordinary coordinate banks feeding the quartic cut. -/
@[expose] public def fineCoordinates := fineRefinement.prepareCoordinates

/-- The same internal fine contacts that build the cut and certify the original vertex stars. -/
@[expose] public def fineInternal :=
  PuncturedFaces.CellMeshes.Refinement.Coordinates.prepareInternalContacts ordinary.1.cells
    fineRefinement fineCoordinates

/-- The original signed exterior locations retained by the quartic fine sewing. -/
@[expose] public def fineLocations := Exteriors.Sewing.prepareCoordinates ordinary.1.cells fineRefinement
  capped.fineRealized.sewn.1 capped.fineRealized.sewn.2 fineCoordinates

/-- The exact paid exterior contacts feeding the original quartic cut and vertex stars. -/
@[expose] public def fineContacts := capped.fineRealized.sewn.2.prepareContacts fineCoordinates fineLocations

/-- The actual compact assembly consumes all of its residual boundary occurrences. -/
public theorem boundary : (compactClosure closed).boundary = [] := compactClosure_boundary closed

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
