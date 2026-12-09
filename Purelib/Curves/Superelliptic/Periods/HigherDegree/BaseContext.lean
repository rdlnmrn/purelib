module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.CutBodyClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.BaseFrame
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.UniformOrdinary

/-! # Compact nominal base-grid context for post-closure period assembly -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (ModelScalars)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid

set_option genInjectivity false in
/-- Curve, certified branch neighborhoods, and saved infinity chart data. -/
public structure BaseCharts where
  /-- Sheet count `m ≥ 2`. -/
  sheets : Nat
  /-- Underlying superelliptic curve. -/
  curve : Curve sheets
  /-- Certified branch neighborhoods. -/
  neighborhoods : Neighborhoods curve
  /-- Higher-degree condition `1 < deg(f)`. -/
  higher : 1 < curve.polynomial.natDegree
  /-- Saved infinity root products. -/
  products : RootProducts curve
  /-- Saved infinity component coordinates. -/
  charts : ComponentCoordinates products
  /-- Reference differential row polynomials. -/
  refRows : curve.RowPolynomials (referenceCoefficients curve)

set_option genInjectivity false in
/-- Nominal context record bundling the curve, branch grid, ordinary mesh, and energy floors. -/
public structure BaseContext where
  /-- Curve, branch neighborhoods, and infinity chart data. -/
  base : BaseCharts
  /-- Saved boundary grid at floor 7. -/
  saved : BoundaryGrid (prepareReciprocals base.charts base.refRows 3) base.neighborhoods base.higher 7
  /-- Fixed-slope frame on `saved.source`. -/
  frame : FixedSlopeFrame saved.source
  /-- Prepared lifted meshes on `frame.domains`. -/
  prepared : LiftedMeshes frame.domains.val.bank ⟨base.sheets, base.neighborhoods.sheetsPositive⟩
  /-- Coarse vertex realization. -/
  realized : prepared.VertexPreparation
  /-- Ordinary mesh agreement between `saved` and `frame.domains`. -/
  sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩
  /-- Model scalars on `prepared`. -/
  scalars : ModelScalars prepared
  /-- Uniform ordinary energy floor and tolerance. -/
  uniformOrdinary : UniformOrdinaryFloor prepared scalars
  /-- Infinity disk chord upper bound. -/
  diskChordMax : {maximum : Rational // 0 < maximum ∧
    2 * uniformDiskSlope base.charts * maximum * ((base.sheets : Rational) * 1024 + 1) <
      closedEnergyReserve uniformOrdinary.ordinaryFloor}

/-- Sheet count `m ≥ 2`. -/
@[expose] public def BaseContext.sheets (b : BaseContext) : Nat := b.base.sheets
/-- Underlying superelliptic curve. -/
@[expose] public def BaseContext.curve (b : BaseContext) : Curve b.sheets := b.base.curve
/-- Certified branch neighborhoods. -/
@[expose] public def BaseContext.neighborhoods (b : BaseContext) : Neighborhoods b.curve := b.base.neighborhoods
/-- Higher-degree condition `1 < deg(f)`. -/
public theorem BaseContext.higher (b : BaseContext) : 1 < b.curve.polynomial.natDegree := b.base.higher
/-- Saved infinity root products. -/
@[expose] public def BaseContext.products (b : BaseContext) : RootProducts b.curve := b.base.products
/-- Saved infinity component coordinates. -/
@[expose] public def BaseContext.charts (b : BaseContext) : ComponentCoordinates b.products := b.base.charts
/-- Reference differential row polynomials. -/
@[expose] public def BaseContext.refRows (b : BaseContext) :
    b.curve.RowPolynomials (referenceCoefficients b.curve) := b.base.refRows

/-- Mesh identity projected from `b.sameOrdinary`. -/
public theorem BaseContext.sameMesh (b : BaseContext) :
    let Mesh := fun f : (base : BoundaryGrid.Source b.neighborhoods b.higher) × BoundaryGrid.Framing base =>
      BoundaryGrid.Meshes f.2
    (⟨⟨b.saved.source, b.saved.framed⟩, b.saved.meshes⟩ : Sigma Mesh) =
      ⟨⟨b.saved.source, b.frame.domains.val⟩, b.prepared⟩ :=
  sameMesh_of b.sameOrdinary

/-- Positivity of `b.uniformOrdinary.ordinaryFloor`. -/
public theorem BaseContext.ordFloorPos (b : BaseContext) :
    0 < b.uniformOrdinary.ordinaryFloor :=
  b.uniformOrdinary.ordinaryFloor_pos

end Purelib.Curves.Superelliptic.Periods.HigherDegree
