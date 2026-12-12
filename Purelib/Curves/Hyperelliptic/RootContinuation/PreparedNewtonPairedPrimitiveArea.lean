module
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Roots.Newton.NewtonBandBounds
import Purelib.Roots.Newton.NewtonBandDifferentials
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedParent
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedPrimitives
import Purelib.Data.Rat.Fraction
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedIncrements
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Roots.State.Raw

import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Boundary.HandleAreaBounds
public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedVertices
public import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Integration.PreparedPairedModelAccuracy
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Purelib.Curves.Hyperelliptic.Integration.PreparedModelAccuracy
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Polynomial.Dense.Evaluation
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Integration.Periods
open Purelib.Integration.Readings

public section

/-! Full paired primitive area is compared at every actual intermediate vertex.
The quadratic error and both factors of the edge count remain explicit. -/
namespace Purelib.Integration.Path.PairedIncrementArea

open Purelib
open Purelib.Data.Rat
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Periods.CenteredBilinearPath (area)
open Purelib.Algebra.FiniteSum.Fin (sumFin_succ)
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Algebra in
open Purelib.Data.Gaussian in
open Purelib.Integration.Path in
open Purelib.Topology.Polygon in
/-- The area of original indexed prefix totals equals the retained ordered trace area.

The initial primitive point and exact increment list remain fixed; finite-sum transport preserves each original oriented
edge. -/
theorem indexed_prefix_area (values : List Stokes.PrimitivePoint) (start : Stokes.PrimitivePoint) :
    CenteredBilinearPath.area
      (fun vertex : Fin (values.length + 1) => start.add (PairedIncrementArea.total (values.take vertex.val))) =
        PairedIncrementArea.traceArea start values := by
  induction values generalizing start with
  | nil => rfl
  | cons first rest ih =>
    have reassociate : CenteredBilinearPath.area
        (fun vertex : Fin (rest.length + 1) => start.add (first.add (PairedIncrementArea.total (rest.take vertex.val))))
          =
        CenteredBilinearPath.area
          (fun vertex : Fin (rest.length + 1) => (start.add first).add (PairedIncrementArea.total (rest.take
            vertex.val))) := by
      apply FiniteSum.Fin.sumFin_congr
      intro edge
      apply congrArg₂ Stokes.edgeArea
      · exact congrArg₂ Stokes.PrimitivePoint.mk (Basic.add_assoc _ _ _).symm (Basic.add_assoc _ _ _).symm
      · exact congrArg₂ Stokes.PrimitivePoint.mk (Basic.add_assoc _ _ _).symm (Basic.add_assoc _ _ _).symm
    calc
      _ = Stokes.edgeArea start (start.add first) +
        CenteredBilinearPath.area
          (fun vertex : Fin (rest.length + 1) => start.add (first.add (PairedIncrementArea.total (rest.take
            vertex.val)))) := by
        rw [CenteredBilinearPath.area, FiniteSum.Fin.sumFin_succ]
        apply congrArg₂ (fun left right : PairedIncrementArea.Gaussian => left + right)
        · simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero,
            List.take_zero, List.take_succ_cons, PairedIncrementArea.total, List.map_cons, List.map_nil,
              Data.Gaussian.Norm.Sum.Basic.gaussianSum,
            Stokes.PrimitivePoint.add, Basic.add_zero, -eq_self, -iff_self]
          rfl
        · apply FiniteSum.Fin.sumFin_congr
          intro edge
          rfl
      _ = Stokes.edgeArea start (start.add first) + PairedIncrementArea.traceArea (start.add first) rest := by
        rw [reassociate, ih]
      _ = _ := rfl

end Purelib.Integration.Path.PairedIncrementArea

namespace Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedParent.PairedBoundaryParent

open Purelib
open Purelib.Data.Rat
attribute [local congr] Purelib.Algebra.FiniteSum.Fin.sumFin_congr
open Purelib.Roots.Newton.Band
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin_sub)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedPrimitives.Request (PrimitiveComparison)
open Purelib.Roots.Newton.NewtonBandBounds (Profile)
open Purelib.Roots.Newton.NewtonBandDifferentials (DifferentialProfile)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples (PreparedBandRequest)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedParent (PairedBoundaryParent)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Periods.CenteredBilinearPath (area)
variable {genus count index : Nat} {curve : HyperellipticCurve genus} {differential
  other : Differential genus}
  {ambient : Purelib.Geometry.Rational.Box} {current : Purelib.Roots.State.Raw.RawWindingState
    curve.polynomial ambient}
  {profile : Profile curve.squarefree current.box} {fixed : DifferentialProfile profile differential.exponent}
  {target : Purelib.Data.Rat.Fraction.Rational} {request : PreparedBandRequest fixed target} {parent : CenteredEdge
    curve differential}

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Topology.Surface.Boundary in
open Purelib.Topology.Surface in
/-- Bound an original edge-area perturbation from its retained endpoint magnitudes and errors.

The separate endpoint bounds give 24 times magnitude times error plus 16 times error squared. -/
private theorem edge_difference {first last changedFirst changedLast : PrimitivePoint}
    {magnitude error : Fraction.Rational} (firstBound : PrimitiveAreaBounds.PrimitivePoint.Bounded first magnitude)
      (lastBound : PrimitiveAreaBounds.PrimitivePoint.Bounded last magnitude)
    (firstError : PrimitiveAreaBounds.PrimitivePoint.Bounded (changedFirst.sub first) error) (lastError :
      PrimitiveAreaBounds.PrimitivePoint.Bounded (changedLast.sub last) error) :
    normSq (edgeArea changedFirst changedLast - edgeArea first last) ≤
      24 * magnitude * error + 16 * error^2 := by
  have expanded : edgeArea changedFirst changedLast - edgeArea first last =
      edgeArea (changedFirst.sub first) changedLast + edgeArea first (changedLast.sub last) := by
    simp only [edgeArea, PrimitivePoint.sub, -eq_self, -iff_self]
    ring1
  rw [expanded]
  have firstArea := PrimitiveAreaBounds.PrimitivePoint.area_bound firstError
    (Boundary.HandleAreaBounds.PrimitivePoint.perturbation_bounded lastBound lastError)
  have lastArea := PrimitiveAreaBounds.PrimitivePoint.area_bound firstBound lastError
  rw [← Norm.Basic.normSq_eq_canonical] at firstArea lastArea
  exact ((Norm.Bounds.normSq_add_le_two _ _).trans
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Order.Arithmetic.add_le_add_direct firstArea lastArea) (by decide))).trans_eq (by ring1)

open Purelib.Algebra in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Topology.Surface.Boundary in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Bound the original primitive-versus-numerical vertex area using retained prefix comparisons.

The exact increment count squared multiplies the same endpoint perturbation estimate, with the original density sum,
movement and maximum model error. -/
theorem primitive_area_error_le (paired : PairedBoundaryParent request parent other)
    (otherProfile : DifferentialProfile profile other.exponent)
    (first : PrimitiveComparison paired.refinement.first count index)
    (second : PrimitiveComparison paired.refinement.second count index) :
    normSq (area (fun vertex : Fin ((PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired).length + 1)
      => paired.primitiveVertex first second vertex.val) -
      area (fun vertex : Fin ((PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired).length + 1) =>
        paired.numericalVertex vertex.val)) ≤
      ((PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired).length : Fraction.Rational)^2 *
        (24 * ((PreparedNewtonBandSamples.Sample.preparedDensity request.sample fixed request.error +
          PreparedNewtonBandSamples.Sample.preparedDensity request.sample otherProfile request.error) *
            PreparedPrimitiveRequests.movement parent) *
          max first.comparison.bound second.comparison.bound +
            16 * (max first.comparison.bound second.comparison.bound)^2) := by
  have estimate := Norm.Sum.Indexed.normSq_sumFin_le
    (fun edge : Fin (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired).length =>
      edgeArea (paired.primitiveVertex first second edge.val)
          (paired.primitiveVertex first second (edge.val + 1)) -
        edgeArea (paired.numericalVertex edge.val) (paired.numericalVertex (edge.val + 1)))
    _ (fun edge => edge_difference (paired.numericalVertex_bounded otherProfile edge.val)
      (paired.numericalVertex_bounded otherProfile (edge.val + 1))
      (paired.vertices_accurate first second edge.val) (paired.vertices_accurate first second (edge.val + 1)))
  rw [FiniteSum.Fin.sumFin_sub] at estimate
  exact estimate

open Purelib.Data.Gaussian in
open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- The area of original numerical prefix vertices is exactly the retained zero-anchored trace area. -/
theorem numerical_area_readback (paired : PairedBoundaryParent request parent other) :
    area (fun vertex : Fin ((PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired).length + 1) =>
      paired.numericalVertex vertex.val) =
      PairedIncrementArea.traceArea PrimitivePoint.zero (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments
        paired) := by
  have readback := PairedIncrementArea.indexed_prefix_area
    (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired) PrimitivePoint.zero
  simpa only [area, numericalVertex, PairedIncrementArea.total, PrimitivePoint.zero, PrimitivePoint.add,
    Basic.zero_add, -eq_self, -iff_self] using readback

open Purelib.Data.Rat in
open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Topology.Surface.Boundary in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Compare the original primitive vertex area directly with the retained numerical trace.

The exact numerical-area readback preserves the original count, density and maximum-error factors of the vertex
comparison. -/
theorem primitive_trace_area_error_le (paired : PairedBoundaryParent request parent other)
    (otherProfile : DifferentialProfile profile other.exponent)
    (first : PrimitiveComparison paired.refinement.first count index)
    (second : PrimitiveComparison paired.refinement.second count index) :
    normSq (area (fun vertex : Fin ((PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired).length + 1)
      => paired.primitiveVertex first second vertex.val) -
      PairedIncrementArea.traceArea PrimitivePoint.zero (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments
        paired)) ≤
      ((PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired).length : Fraction.Rational)^2 *
        (24 * ((PreparedNewtonBandSamples.Sample.preparedDensity request.sample fixed request.error +
          PreparedNewtonBandSamples.Sample.preparedDensity request.sample otherProfile request.error) *
            PreparedPrimitiveRequests.movement parent) *
          max first.comparison.bound second.comparison.bound +
            16 * (max first.comparison.bound second.comparison.bound)^2) := by
  have bounded := paired.primitive_area_error_le otherProfile first second
  rw [paired.numerical_area_readback] at bounded
  exact bounded

end Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedParent.PairedBoundaryParent
