module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Energy.AffineTriangle

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisBounds
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisRequest
import Purelib.Integration.Path.Dyadic.RadialTriangles
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Readings.AffineBasisEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.RootRadialBasisEnergy
public import Purelib.Curves.Hyperelliptic.RootContinuation.RootRadialBasisRequest
public import Purelib.Curves.Hyperelliptic.RootContinuation.RootRadialBoundary
import Purelib.Integration.Rectangular.RootRadialGeometry
import Purelib.Integration.Rectangular.RootRadialRefinement
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexPaths
import Purelib.Curves.Hyperelliptic.RootContinuation.RootRadialBasisBoundary
import Mathlib.Algebra.Ring.Defs
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Integration.InverseModel.InverseModelRootChannels
import Purelib.Integration.InverseModel.InverseModelRootSamples
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootChannelOwnership
import Purelib.Integration.Surface.PreparedSurfaceCoercivity
import Purelib.Curves.Hyperelliptic.Topology.PreparedSurfacePartitions
import Purelib.Curves.Hyperelliptic.Topology.PrimitiveSurfaceBudget
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Tactic.Ring

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

open Purelib.Algebra

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

public section

/-! Homogeneous fan data on every actual retained odd chart segment.
Internal radial terms cancel through the retained coordinate chain. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisEnergy

open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Integration.Rectangular.RootRadialGeometry
open Purelib.Curves.Hyperelliptic.RootContinuation

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {edge : ClearSheetContinuation.Subdivision.ParameterEdge} {cell :
    UniformReciprocalCover.Cell data edge}
  {regular : RegularBounds.Data cap} {model :
    UniformReciprocalRootChannels.RootModel cell}
  {comparison : ArcSamples.Data regular cell} {target :
    InverseRootPolynomial.Coordinate} {floor : Nat}
  {index stage : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {sample : ArcSamples.Sample comparison capSample}

namespace AreaRequest.Evaluation

/-- The fan needs only the actual segment coordinates and their finite geometry. -/
@[expose] def BasisFanGeometry (segments : List (VertexPaths.Segment regular model
  sample target floor stage)) : Prop :=
  ∀ segment ∈ segments,
    Gaussian.Norm.Basic.normSq segment.last.root.coordinate ≤ 2 ∧ Gaussian.Norm.Basic.normSq
      segment.first.root.coordinate ≤ 2 ∧
    0 ≤ Energy.AffineTriangle.crossEnergy segment.last.root.coordinate segment.first.root.coordinate

variable {path : List (VertexPaths.Segment regular model sample target floor
  stage)}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}
  {bounds : CapBasisBounds.RegularBasisBounds polynomials
    domain}
  {number energyFloor : Nat} {energyTarget : InverseRootPolynomial.Coordinate}
  {basisRequest : CapBasisRequest.RegularBasisRequest bounds number
    energyTarget energyFloor}
  {parameters : Path.Dyadic.RadialTriangles.Parameters basisRequest.depth}

/-- One original fan segment's radial refinement, cached basis values and paid surface budget.

The segment membership and exact total charge bind the energy comparison to the same retained fan. -/
structure ArcBasisEnergy (path : List (VertexPaths.Segment regular model sample
  target floor stage))
    (parameters : Path.Dyadic.RadialTriangles.Parameters basisRequest.depth) where
  /-- The original retained fan segment. -/ segment : VertexPaths.Segment regular
    model sample target floor stage
  /-- This segment belongs to the original evaluated fan. -/ member : segment ∈ path
  /-- The actual radial refinement at its original endpoints. -/ refinement :
    RootRadialRefinement.Refinement segment.last.root.coordinate segment.first.root.coordinate
    parameters
  /-- The cached basis values on this same refinement. -/ values : RootRadialBasisEnergy.BasisValues
    refinement polynomials
  /-- The retained local surface budget. -/ budget : Readings.AffineBasisEnergy.AffineBasis.SurfaceBudget values.basis
  /-- The budget total is exactly the fixed original coefficient scale times the local tolerance. -/ budget_total :
    budget.total = 128 * (2 * bounds.coefficient + 3) * basisRequest.tolerance.epsilon

constructive_injectivity ArcBasisEnergy

namespace ArcBasisEnergy

/-- Prepare the actual segment refinement and cache its basis values and surface budget from the supplied fan geometry.
-/
@[expose] def build (path : List (VertexPaths.Segment regular model sample target
  floor stage))
    (polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box)
    {bounds : CapBasisBounds.RegularBasisBounds polynomials
      domain}
    (basisRequest : CapBasisRequest.RegularBasisRequest bounds number
      energyTarget energyFloor)
    (geometry : BasisFanGeometry path)
    (parameters : Path.Dyadic.RadialTriangles.Parameters basisRequest.depth)
    (segment : VertexPaths.Segment regular model sample target floor stage)
    (member : segment ∈ path) :
      ArcBasisEnergy (basisRequest :=
      basisRequest) path parameters := by
  have bounds := geometry segment member
  let refinement := RootRadialRefinement.Refinement.build bounds.1 bounds.2.1 bounds.2.2 parameters
  let values := RootRadialBasisEnergy.BasisValues.build refinement polynomials
  let budget := RootRadialBasisRequest.surfaceBudget basisRequest values
  exact ⟨segment, member, refinement, values, budget, RootRadialBasisRequest.surfaceBudget_total
    basisRequest values⟩

/-- Prepare energy entries for the supplied original fan segments in order. -/
@[expose] def buildMany (path : List (VertexPaths.Segment regular model sample
  target floor stage))
    (polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box)
    {bounds : CapBasisBounds.RegularBasisBounds polynomials
      domain}
    (basisRequest : CapBasisRequest.RegularBasisRequest bounds number
      energyTarget energyFloor)
    (geometry : BasisFanGeometry path)
    (parameters : Path.Dyadic.RadialTriangles.Parameters basisRequest.depth) :
    (segments : List (VertexPaths.Segment regular model sample target floor stage))
      →
    (∀ segment ∈ segments, segment ∈ path) → List
      (ArcBasisEnergy (basisRequest :=
      basisRequest) path parameters)
  | [], _ => []
  | segment :: segments, within =>
      build path polynomials
        basisRequest geometry parameters segment (within segment List.mem_cons_self) ::

          buildMany
          path polynomials basisRequest geometry parameters segments
          (fun other member => within other (List.mem_cons_of_mem segment member))

/-- The energy entries retain exactly the supplied original segment list. -/
theorem buildMany_segments (path : List (VertexPaths.Segment regular model sample
  target floor stage))
    (polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box)
    {bounds : CapBasisBounds.RegularBasisBounds polynomials
      domain}
    (basisRequest : CapBasisRequest.RegularBasisRequest bounds number
      energyTarget energyFloor)
    (geometry : BasisFanGeometry path)
    (parameters : Path.Dyadic.RadialTriangles.Parameters basisRequest.depth) :
    (segments : List (VertexPaths.Segment regular model sample target floor stage))
      →
    (within : ∀ segment ∈ segments, segment ∈ path) →
    (buildMany path
      polynomials basisRequest geometry parameters segments within).map
      ArcBasisEnergy.segment = segments
  | [], _ => rfl
  | segment :: segments, within => by
      change segment :: _ = segment :: segments
      exact congrArg (List.cons segment)

          (buildMany_segments
          path polynomials basisRequest geometry parameters segments
          (fun other member => within other (List.mem_cons_of_mem segment member)))

/-- The total retained budget is the original segment count times the fixed local budget. -/
theorem budget_sum (entries : List
  (ArcBasisEnergy (basisRequest :=
  basisRequest) path parameters)) :
    Squares.coordinateSum (entries.map (fun entry => entry.budget.total)) =
      (entries.length : InverseRootPolynomial.Coordinate) * (128 * (2 * bounds.coefficient + 3) *
        basisRequest.tolerance.epsilon) := by
  induction entries with
  | nil => change 0 = 0 * _; ring1
  | cons head tail ih =>
      change head.budget.total + Squares.coordinateSum (tail.map (fun entry => entry.budget.total)) =
        _
      rw [head.budget_total, ih, List.length_cons, Nat.cast_succ]
      ring1

/-- The retained budget controls the actual finite boundary energy homogeneously in the coefficient norm. -/
theorem sum_lower (entries : List
  (ArcBasisEnergy (basisRequest :=
  basisRequest) path parameters))
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    -(Readings.PreparedObservationCoercivity.coefficientNormSq coefficients * Squares.coordinateSum
      (entries.map (fun entry => entry.budget.total))) ≤
      (Gaussian.Norm.Sum.Basic.gaussianSum (entries.map (fun entry => (entry.budget.sample
        coefficients).boundaryArea))).im / 4 := by
  induction entries with
  | nil =>
    change -(Readings.PreparedObservationCoercivity.coefficientNormSq coefficients * 0) ≤ 0 / 4; rw
      [Fraction.Field.mul_zero_direct]; decide
  | cons head tail ih =>
      have bound := Fraction.Order.Arithmetic.add_le_add_direct (head.values.lower head.budget coefficients) ih
      change -(Readings.PreparedObservationCoercivity.coefficientNormSq coefficients * (head.budget.total +
        Squares.coordinateSum (tail.map (fun entry => entry.budget.total)))) ≤
        ((head.budget.sample coefficients).boundaryArea + Gaussian.Norm.Sum.Basic.gaussianSum (tail.map (fun entry
          => (entry.budget.sample coefficients).boundaryArea))).im / 4
      rw [Gaussian.Basic.add_im]
      exact (by ring1 : -(Readings.PreparedObservationCoercivity.coefficientNormSq coefficients * (head.budget.total +
        Squares.coordinateSum (tail.map (fun entry => entry.budget.total)))) =
        -(Readings.PreparedObservationCoercivity.coefficientNormSq coefficients * head.budget.total) +
          -(Readings.PreparedObservationCoercivity.coefficientNormSq coefficients *
            Squares.coordinateSum (tail.map (fun entry => entry.budget.total)))).trans_le
        (bound.trans_eq (by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1))

/-- The actual fan boundary sum telescopes to its original reversed arc sum and two endpoint radial terms. -/
theorem boundary_sum (entries : List
  (ArcBasisEnergy (basisRequest :=
  basisRequest) path parameters))
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) {first last :
      InverseRootPolynomial.Gaussian}
    (chain : VertexPaths.Segment.From first (entries.map
      ArcBasisEnergy.segment) last) :
    Gaussian.Norm.Sum.Basic.gaussianSum (entries.map (fun entry => (entry.budget.sample
      coefficients).boundaryArea)) =
      Gaussian.Norm.Sum.Basic.gaussianSum (entries.map (fun entry => arcArea
        (polynomials.value coefficients) basisRequest.depth
        entry.segment.last.root.coordinate entry.segment.first.root.coordinate)) +
      radialArea (polynomials.value coefficients) basisRequest.depth last -
      radialArea (polynomials.value coefficients) basisRequest.depth first := by
  induction entries generalizing first with
  | nil => change first = last at chain; rw [chain]; change 0 = 0 + _ - _; ring1
  | cons head tail ih =>
      change first = head.segment.first.root.coordinate ∧ VertexPaths.Segment.From
        head.segment.last.root.coordinate (tail.map
        segment) last at chain
      change (head.budget.sample coefficients).boundaryArea + Gaussian.Norm.Sum.Basic.gaussianSum (tail.map (fun
        entry => (entry.budget.sample coefficients).boundaryArea)) =
        (arcArea (polynomials.value coefficients) basisRequest.depth
          head.segment.last.root.coordinate head.segment.first.root.coordinate +
          Gaussian.Norm.Sum.Basic.gaussianSum (tail.map (fun entry => arcArea
            (polynomials.value coefficients) basisRequest.depth
            entry.segment.last.root.coordinate entry.segment.first.root.coordinate))) + _ - _
      rw [head.values.boundary_eq_arcs head.budget coefficients, ih chain.2, chain.1]
      ring1

end ArcBasisEnergy
end AreaRequest.Evaluation
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisEnergy
