module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim.Euler
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimGreenPolygonMask
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimGreenPolygonContour
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleAngularEuler
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Tactic.Ring

/-! # Geometric allowance for the original finite trimmed Euler comparison -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank.FiniteEulerComparison

open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary (ReadingRequest)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} {closed : ClosedBank attempts} {start : Fin count}
variable {orbit : Orbit closed.permutation start}
variable {requests : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim}
variable {observed : BoundaryObservation orbit requests} {clock : Quadrature}
variable {paths : ∀ position : Fin orbit.length, Observation.AngularObservation (observed.get position) clock}
variable {ambient : Box} {normal : Fin 3} {patch : Patch equation ambient normal}
variable {first : DerivativeRanges equation ambient} {jet : PolynomialJet first}
variable {period : Quadrature} {depth areaDepth spatialDepth : Nat}
variable {area : PolygonGreen.UniformArea patch trim jet period areaDepth spatialDepth}
variable {boundary : BoundaryTotal observed} {region : Region [closed.keptPolygon orbit]}
variable {loops : List (List (Point Rational))} {expanded : Region loops}

/-- The observed finite Euler radius is bounded by the separate original geometric fees.

The signed lift supplies the independent kept polygon's Euler value. The
Green region is certified by the connection reading to come from the
sampled contour or the kept-wall polygon. Its Green, mask and connection
readings use that same region. The original area enclosure and terminal
geodesic fee each appear once.
-/
public theorem radius_le_of_geometry (comparison : FiniteEulerComparison area boundary region)
    (polygon : PolygonGreen.Reading patch jet period depth expanded)
    (overlap : PolygonGreen.MaskReading polygon area)
    (connection : closed.ConnectionPolygon orbit paths boundary polygon)
    {cutoff : Nat × Nat} {angularBudget retag : Rational}
    (angular : FrameWord.EulerAngularPayment boundary region period clock cutoff angularBudget retag) :
    comparison.radius ≤
      (polygon.fee + (overlap.densityRetag + overlap.branches.keptDeficit +
        overlap.branches.discardedExcess + overlap.branches.mixedDiscrepancy) +
        (connection.connectorFee + connection.polygonFee) +
      (angular.retagValue + angularBudget)) +
        area.enclosure.width + boundary.terminalGeodesic := by
  let curvature := area.value
  let smooth := boundary.terms.connection
  let turn := boundary.terms.angular
  let polygonArea := polygon.nominalArea
  let polygonEdge := polygon.boundary
  let euler := projectedEuler region
  let overlapCharge := overlap.densityRetag + overlap.branches.keptDeficit +
    overlap.branches.discardedExcess + overlap.branches.mixedDiscrepancy
  have anglePaid : Fraction.abs (turn - euler) ≤ angular.retagValue + angularBudget := by
    unfold euler
    rw [projectedEuler_read]
    exact angular.paid
  have areaPaid : Fraction.abs (curvature - polygonArea) ≤ overlapCharge :=
    (Bounds.Abs.abs_sub_comm_direct _ _).le.trans overlap.bound
  have contourPaid : Fraction.abs (smooth - polygonEdge) ≤ connection.connectorFee + connection.polygonFee :=
    connection.gap_le
  have central : Fraction.abs (area.value + boundary.terms.geodesic - euler) ≤
      polygon.fee + overlapCharge + (connection.connectorFee + connection.polygonFee) +
        (angular.retagValue + angularBudget) := by
    change Fraction.abs (curvature + (turn + smooth) - euler) ≤ _
    rw [show curvature + (turn + smooth) - euler =
      (((polygonArea + polygonEdge) + (curvature - polygonArea)) + (smooth - polygonEdge)) + (turn - euler) by ring1]
    have greenAndArea := (Bounds.Abs.abs_add_le_direct (polygonArea + polygonEdge) (curvature - polygonArea)).trans
      (Arithmetic.add_le_add_direct polygon.bound areaPaid)
    have greenAndConnection := (Bounds.Abs.abs_add_le_direct
      ((polygonArea + polygonEdge) + (curvature - polygonArea)) (smooth - polygonEdge)).trans
        (Arithmetic.add_le_add_direct greenAndArea contourPaid)
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct greenAndConnection anglePaid)
  rw [comparison.radius_eq]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct central (Basic.le_refl _)) (Basic.le_refl _)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank.FiniteEulerComparison
