module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.CanonicalFrame
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClosedCut

/-! # Curve-only base infinity charts, canonical fixed-slope frame, and uniform floors -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.Framed (prepareFixedSlopeFrame)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid

set_option genInjectivity false in
/-- Nominal Stage 1 bundle: base charts, canonical fixed-slope frame, boundary fibres, and uniform floors. -/
public structure PreparedBase {sheets : Nat} (curve : Curve sheets)
    (atLeastTwo : 2 ≤ sheets) (higher : 1 < curve.polynomial.natDegree)
    (posDim : 0 < curve.differentialDimension) where
  /-- Isolated branch neighborhoods of the curve's finite roots. -/
  neighborhoods : Neighborhoods curve
  /-- Infinity root products for the curve. -/
  products : RootProducts curve
  /-- Infinity component coordinates. -/
  charts : ComponentCoordinates products
  /-- Reference row polynomials (constant-one vector) indexing the coefficient-independent geometry. -/
  refRows : curve.RowPolynomials (referenceCoefficients curve)
  /-- Saved boundary grid over the reference reciprocal preparation. -/
  saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7
  /-- Retained boundary fibres on `saved` at request level 11. -/
  fibres : saved.Fibres 11
  /-- Retained boundary endpoints on `saved`. -/
  endpoints : saved.Endpoints fibres
  /-- Canonical fixed-slope frame whose `domains.val` is definitionally `saved.framed`. -/
  canonFrame : CanonicalFixedSlopeFrame saved
  /-- Uniform ordinary and infinity-disk floors on `saved`. -/
  floors : UniformFloors (prepareReciprocals charts refRows 3) saved.source canonFrame.toFrame
    ⟨⟨saved, rfl⟩, fibres, endpoints⟩ ⟨saved.meshes, saved.realized⟩

set_option cleanup.letToHave false in
/-- Prepare the base infinity charts, canonical fixed-slope frame, and uniform energy floors from the curve alone. -/
public def prepareBase {sheets : Nat} (curve : Curve sheets)
    (atLeastTwo : 2 ≤ sheets) (higher : 1 < curve.polynomial.natDegree)
    (posDim : 0 < curve.differentialDimension) :
    PreparedBase curve atLeastTwo higher posDim :=
  let neighborhoods := curve.branchNeighborhoods
  let products := RootProducts.ofCurve curve
  let charts := RootProducts.ComponentCoordinates.ofProducts products
  let refRows := curve.prepareRowPolynomials (referenceCoefficients curve)
  let refRetained := prepareReciprocals charts refRows 3
  let radius := prepareParameterRadius curve products charts refRows 3 refRetained 7
  let source0 := BranchGrid.ofRadius curve neighborhoods higher radius.payment.radius.val
    radius.payment.radius.property.2.1
  let sourceRadius0 := BranchGrid.ofRadius_radius curve neighborhoods higher radius.payment.radius.val
    radius.payment.radius.property.2.1
  let fixedFrame0 := prepareFixedSlopeFrame source0
  let frameFibres0 := BoundaryGrid.prepareChartFrameFibres radius source0 fixedFrame0.domains sourceRadius0 11
  let saved := frameFibres0.1.val
  let canonFrame := canonicalFixedSlopeFrame saved source0 fixedFrame0 frameFibres0.1.property
  let frame := canonFrame.toFrame
  let frameFibres : FrameFibres refRetained saved.source frame.domains :=
    ⟨⟨saved, rfl⟩, frameFibres0.2.1, frameFibres0.2.2⟩
  let floors := prepareFloors atLeastTwo posDim refRetained saved.source frame frameFibres
    ⟨saved.meshes, saved.realized⟩
  {
    neighborhoods := neighborhoods
    products := products
    charts := charts
    refRows := refRows
    saved := saved
    fibres := frameFibres0.2.1
    endpoints := frameFibres0.2.2
    canonFrame := canonFrame
    floors := floors
  }

end Purelib.Curves.Superelliptic.Periods.HigherDegree
