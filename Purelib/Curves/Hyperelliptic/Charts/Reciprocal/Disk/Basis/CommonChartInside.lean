module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartGeometry
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectorBank

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-! Endpoint containment projection from retained common chart geometry. -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartGeometry.Geometry

open Purelib.Curves
open Purelib.Geometry
open Purelib.Curves.Hyperelliptic

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus}
  {differential : Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap : ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent}
  {data : UniformReciprocalModels.Data patch count}
  {cover : UniformReciprocalCover.Cover data} {covers : SourceLocations.BasisSourceCovers parent}
  {regular : RegularBounds.Data cap}
  {depth floor sourceFloor : Nat} {target sourceTarget : InverseRootPolynomial.Coordinate}
  {index minimum stage : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}
  {anchorBank : UniformReciprocalPrimitives.PrimitiveCells data index cover.mesh.edges}
  {bank : SourceLocations.BasisSourceLocations.SampleBank covers index}

/-- Extract both endpoint containment certificates for every original interval from the retained common chart geometry.
-/
theorem inside : {intervals : List (CommonCover.BasisCommonInterval cover covers)} →
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals) →
    (plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests) →
    (readings : CommonChartReadings.BasisCommonChartRequests.Plans.Readings anchorBank
      bank stage requests plans) →
    Geometry requests plans readings →
      CommonConnectorBank.Inside requests plans readings
  | _, .nil, _, _, _ => True.intro
  | _, .cons _ tail, plans, readings, certified =>
      ⟨certified.1, certified.2.1,
        Geometry.inside tail plans.2 readings.2 certified.2.2.2⟩

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartGeometry.Geometry
