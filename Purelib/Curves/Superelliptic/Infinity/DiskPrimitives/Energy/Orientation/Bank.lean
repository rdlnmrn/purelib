module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Orientation.Rim
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
import Purelib.Data.Vector.Dependent
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.Fin.Cyclic.Successor

/-! # Signed faces of the exact retained disk family -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Energy.AffineTriangle
  (crossEnergy crossEnergy_pos_of_inversePower_payment)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}

/-- The original observed rim orientations supply every saved face's area sign.

The bank is the held dependent disk table. Each program is read against
its original row's cached chart and observation stage. Its successor is
the actual cyclic successor on that same original word.
-/
public theorem DiskRimPreparation.bank_cornerArea_nonnegative_of_program_orientation
    {retained : ReciprocalPreparation charts rows start}
    {original count : Nat} {word : Fin count → List (OrientedEdge original)}
    {disk : (row : Fin count) → Disk row (word row)}
    {chart : Fin count → Fin prepared.components.components.length}
    {rim : (row : Fin count) → Fin (word row).length → ChartParameter retained (chart row)}
    {observationStage modelStage : Nat}
    (bank : DependentVector (fun row => retained.DiskRimPreparation (chart row) (disk row)
      (rim row) observationStage modelStage))
    (program : (row : Fin count) → Fin (word row).length → GeometricApproximation)
    (read : ∀ row position, program row position = (rim row position).val)
    (sign : ∀ (row : Fin count) (position : Fin (word row).length),
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      0 < crossEnergy ((program row next).sample observationStage) ((program row position).sample observationStage)) :
    ∀ (row : Fin count) (face : Fin (disk row).1.length),
      0 ≤ coordinateTriangleArea ((bank.get row).cornerPoint face 0)
        ((bank.get row).cornerPoint face 1) ((bank.get row).cornerPoint face 2) := by
  intro row
  exact (bank.get row).cornerArea_nonnegative_of_installed_program_orientation (program row) (read row) (sign row)

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
