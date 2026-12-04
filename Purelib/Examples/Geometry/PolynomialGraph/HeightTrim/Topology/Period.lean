module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Geometry
public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial
-- The scalar readback uses the definitions of the retained total and the actual residual.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period

/-! # Intrinsic Gauss–Bonnet readings of the exact finite height-trim disk -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialMetric polynomialMetric_admission)

variable {depth : Nat} {saved : Slab unit depth}
variable {proper : (1 / 2 : Rational) < saved.lower.interval.lower}

/-- Read the original finite disk's three signed terms using its exact induced polynomial metric.

The supplied chart floors and original exterior winding belong to the
same checked two-bank decomposition. The metric floors are analytic on
each original rational strip. The reader retains its selected quadrature
and all of the original signed Gaussian, geodesic and corner samples.
-/
public def cappedPeriod (native : Sewing.NativeWinding (saved.sewnDiskRegion proper))
    (banks : Sewing.CheckedBanks (saved.sewnDiskLayout proper)) (request : Request) :
    Sewing.NativeWinding.Reading (saved.sewnDiskRegion proper) (polynomialMetric height) request :=
  native.read banks (polynomialMetric height) (fun bank => polynomialMetric_admission height
    (saved.diskStrip bank).Contains) request

attribute [local irreducible] Slab.sewnDiskLayout Slab.diskLabel in
/-- The actual intrinsic signed reading approximates the disk Euler count to the caller's squared tolerance. -/
public theorem cappedPeriod_paid (native : Sewing.NativeWinding (saved.sewnDiskRegion proper))
    (banks : Sewing.CheckedBanks (saved.sewnDiskLayout proper)) (request : Request) :
    ((cappedPeriod native banks request).total - 1) ^ 2 < request.targetSq := by
  let reading := cappedPeriod native banks request
  have paid := reading.2.2.property
  change (reading.total - ((saved.sewnDiskLayout proper).triangulation.eulerCharacteristic : Rational)) ^ 2 <
    request.targetSq at paid
  rw [saved.sewnDiskEuler proper] at paid
  exact paid

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
