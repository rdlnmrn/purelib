module

public import Purelib.Curves.Superelliptic.Infinity.Boundary.ChartDomains
public import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
public import Purelib.Curves.Superelliptic.Infinity.CapFrame.ExteriorRay.Retag
public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Preparation
import Purelib.Data.Vector.Basic

/-! # Curve-only base infinity charts, frame owners, and ordinary realization identity -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments (OrdinaryRealization)

/-- Reference constant-one coefficient vector used solely to index the coefficient-independent geometry. -/
public def referenceCoefficients {sheets : Nat} (curve : Curve sheets) :
    GaussianVector curve.differentialDimension :=
  vectorOfFn fun _ => 1

/-- The two owner types used by the chart realization's dependent identity. -/
public abbrev FrameOwner {sheets : Nat} {curve : Curve sheets}
    (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) :=
  (source : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing source

/-- Paid ordinary chart frame, fibre cache, and endpoint tables for direct owner parameters. -/
@[expose] public def FrameFibres {sheets : Nat} {curve : Curve sheets}
    {higher : 1 < curve.polynomial.natDegree}
    {neighborhoods : Neighborhoods curve} {products : RootProducts curve}
    {charts : ComponentCoordinates products} {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (refRetained : ReciprocalPreparation charts refRows 3)
    (source : BoundaryGrid.Source neighborhoods higher)
    (domains : BranchGrid.Framed.ChartDomains source) : Type 4 :=
  (saved : {grid : BoundaryGrid refRetained neighborhoods higher 7 //
    (⟨grid.source, grid.framed⟩ : FrameOwner neighborhoods higher) = ⟨source, domains.val⟩}) ×
  (fibres : saved.val.Fibres 11) ×
  saved.val.Endpoints fibres

/-- The transported ordinary mesh and vertex realization equality with the saved boundary grid. -/
@[expose] public def SameOrdinary {sheets : Nat} {curve : Curve sheets}
    {higher : 1 < curve.polynomial.natDegree}
    {neighborhoods : Neighborhoods curve} {products : RootProducts curve}
    {charts : ComponentCoordinates products} {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    {refRetained : ReciprocalPreparation charts refRows 3}
    (saved : BoundaryGrid refRetained neighborhoods higher 7)
    (source : BoundaryGrid.Source neighborhoods higher)
    (domains : BranchGrid.Framed.ChartDomains source)
    (ord : (meshes : BoundaryGrid.Meshes domains.val) × BoundaryGrid.Realized meshes) : Prop :=
  (⟨⟨saved.source, saved.framed⟩, ⟨saved.meshes, saved.realized⟩⟩ :
      OrdinaryRealization neighborhoods higher) =
    ⟨⟨source, domains.val⟩, ord⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
