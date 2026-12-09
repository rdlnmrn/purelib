module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters
import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockProofs
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity

/-! # Zero-binder transport of `ChildRimParameters` across coefficient rows -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid.SourcePayments (ChildRimParameters)

variable {sheets : Nat} {curve : Curve sheets}
  {products : RootProducts curve} {charts : ComponentCoordinates products}
  {c1 c2 c3 : GaussianVector curve.differentialDimension}

/-- Transport `ChildRimParameters` between two coefficient rows with identical geometric programs. -/
@[expose] public def transportChildRim (r1 : curve.RowPolynomials c1) (r2 : curve.RowPolynomials c2)
    {chart : Fin products.components.components.length}
    (child : ChildRimParameters (prepareReciprocals charts r1 3) chart) :
    ChildRimParameters (prepareReciprocals charts r2 3) chart :=
  ⟨child.1, transportChartParameter r1 r2 3 child.2.1, transportChartParameter r1 r2 3 child.2.2⟩

/-- `transportChildRim` preserves the first endpoint's underlying `GeometricApproximation`. -/
public theorem transportChildRim_first_val (r1 : curve.RowPolynomials c1) (r2 : curve.RowPolynomials c2)
    {chart : Fin products.components.components.length}
    (child : ChildRimParameters (prepareReciprocals charts r1 3) chart) :
    (transportChildRim r1 r2 child).2.1.val = child.2.1.val :=
  transportChartParameter_val r1 r2 3 child.2.1

/-- `transportChildRim` preserves the second endpoint's underlying `GeometricApproximation`. -/
public theorem transportChildRim_second_val (r1 : curve.RowPolynomials c1) (r2 : curve.RowPolynomials c2)
    {chart : Fin products.components.components.length}
    (child : ChildRimParameters (prepareReciprocals charts r1 3) chart) :
    (transportChildRim r1 r2 child).2.2.val = child.2.2.val :=
  transportChartParameter_val r1 r2 3 child.2.2

/-- Any two `transportChildRim` transports from the same source share identical first-endpoint programs. -/
public theorem transportChildRim_first_val_eq (r1 : curve.RowPolynomials c1)
    (r2 : curve.RowPolynomials c2) (r3 : curve.RowPolynomials c3)
    {chart : Fin products.components.components.length}
    (child : ChildRimParameters (prepareReciprocals charts r1 3) chart) :
    (transportChildRim r1 r2 child).2.1.val = (transportChildRim r1 r3 child).2.1.val :=
  (transportChildRim_first_val r1 r2 child).trans (transportChildRim_first_val r1 r3 child).symm

end Purelib.Curves.Superelliptic.Periods.HigherDegree
