module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Exterior
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Observation
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Geometry.Rational.Box.Segment

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Reciprocal observations at the actual directed ordinary host -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open PuncturedFaces
open Power.Frame.Preparation.Region.Budget
open Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Curve.RowPolynomials.BoundaryPrimitive (ReciprocalObservation)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells chosenDepth}
  {coordinates : CellMeshes.Refinement.Coordinates refined}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}
  {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current start}
  {tolerance : Fraction.Rational}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}

set_option cleanup.letToHave false in
/-- The reciprocal comparison reads the selected host primitive and original signed query.

The original host supplies the directed affine point, native leaf, sheet
and observation floor. The remote name supplies its own independent start.
-/
@[expose] public def HostReciprocalObservation (paid : LeafRefinements models tolerance)
    (primitives : LeafPrimitives rows models paid.stage)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SourceQuery refined coordinates assembly (sourceOfHost refined assembly cell host) time unit)
    (remote : GeometricApproximation) (remoteStart : Nat) (target : Fraction.Rational) : Type :=
  let position := coordinates.hostPosition cell host
  let payment := paid.get cell position
  let mixed := primitives.atHost cell host
  let read := (refined.mesh cell).vertices.coordinate
  let point := Affine.line (read host.edge.start) (read host.edge.finish - read host.edge.start) time
  ReciprocalObservation remote query.get.geometric (mixed.model.value.eval point)
    payment.lower tolerance remoteStart payment.clock.stage target

/-- Moving a named ordinary stream and base input preserves the reciprocal observation's stored radius. -/
private theorem radius_retag {remote left right : GeometricApproximation} {first last : Canonical}
    {ordinaryLower tolerance target : Fraction.Rational} {remoteStart ordinaryStart : Nat}
    (model : Canonical → Canonical) (stream : left = right) (point : first = last)
    (observed : ReciprocalObservation remote left (model first) ordinaryLower tolerance
      remoteStart ordinaryStart target) :
    let result (name : GeometricApproximation) (base : Canonical) :=
      ReciprocalObservation remote name (model base) ordinaryLower tolerance remoteStart ordinaryStart target
    (Eq.mp (congrArg₂ result stream point) observed).2.2.val = observed.2.2.val := by
  cases stream
  cases point
  rfl

set_option cleanup.letToHave false in
/-- Keep the original host observation together with its scalar radius identity. -/
@[inline] private def prepareHostWithRadius (paid : LeafRefinements models tolerance)
    (primitives : LeafPrimitives rows models paid.stage)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SourceQuery refined coordinates assembly (sourceOfHost refined assembly cell host) time unit)
    (ordered : sources.depth ≤ chosenDepth)
    (remote : GeometricApproximation)
    (matched : NamedEquivalent remote.toApproximation.toNamed query.get.geometric.toApproximation.toNamed)
    (remoteStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    let position := coordinates.hostPosition cell host
    let saved := (((models.get cell).get position.1).get position.2.1).2.val
    let payment := paid.get cell position
    {observed : HostReciprocalObservation paid primitives assembly cell host time unit query remote
      remoteStart target //
      observed.2.2.val = max (1 + 4 / saved.region.bound) (payment.lower / 4)⁻¹} := by
  intro position saved payment
  let mixed := primitives.atHost cell host
  let decoded := queryAtHost refined coordinates assembly cell host time unit query
  let selected := decoded.val
  let read := (refined.mesh cell).vertices.coordinate
  let point := Affine.line (read host.edge.start) (read host.edge.finish - read host.edge.start) time
  have inputRead : selected.input.sample 0 = point :=
    (congrArg (fun input : GeometricApproximation => input.sample 0) (congrArg Prod.fst decoded.property)).trans
      (sourceOfHost_input_sample refined (retained := coordinates) (assembly := assembly)
        (cell := cell) (host := host) (unit := unit) query 0)
  have curveRead : selected.geometric = query.get.geometric := congrArg Prod.snd decoded.property
  have localMatch : NamedEquivalent remote.toApproximation.toNamed selected.geometric.toApproximation.toNamed :=
    matched.transport rfl
      (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed) curveRead.symm)
  let equivalent := remote.equivalent_of_named selected.geometric localMatch
  have ends := models.host_ends_inside ordered cell host
  have inside : saved.aligned.domain.2.val.Contains (selected.input.sample 0) :=
    (congrArg saved.aligned.domain.2.val.Contains inputRead).mpr (Box.contains_line ends.1 ends.2 unit)
  let observed := mixed.prepareReciprocalObservation payment remote selected equivalent inside
    (paid.get_le_stage cell position) remoteStart target positive
  let result (ordinary : GeometricApproximation) (base : Canonical) :=
    ReciprocalObservation remote ordinary (mixed.model.value.eval base) payment.lower tolerance
      remoteStart payment.clock.stage target
  refine ⟨Eq.mp (congrArg₂ result curveRead inputRead) observed, ?_⟩
  have radius := Curve.RowPolynomials.BoundaryPrimitive.prepareReciprocalObservation_radius
    mixed payment remote selected equivalent inside (paid.get_le_stage cell position) remoteStart target positive
  exact (radius_retag _ curveRead inputRead observed).trans radius

set_option cleanup.letToHave false in
/-- Pay the reciprocal discrepancy of the original same-sheet query at its actual host clock.

The host query is transported back to its original local triangle and
reuses both saved programs. The whole-leaf Model and its finite
refinement, floor and point containment stay attached to that triangle.
-/
public def prepareHostReciprocalObservation (paid : LeafRefinements models tolerance)
    (primitives : LeafPrimitives rows models paid.stage)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SourceQuery refined coordinates assembly (sourceOfHost refined assembly cell host) time unit)
    (ordered : sources.depth ≤ chosenDepth)
    (remote : GeometricApproximation)
    (matched : NamedEquivalent remote.toApproximation.toNamed query.get.geometric.toApproximation.toNamed)
    (remoteStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    HostReciprocalObservation paid primitives assembly cell host time unit query remote remoteStart target :=
  (prepareHostWithRadius paid primitives assembly cell host time unit query ordered
    remote matched remoteStart target positive).val

set_option cleanup.letToHave false in
/-- The original directed host uses a fixed reciprocal radius at every observation clock.

The same selected leaf and its paid denominator floor determine the
radius. Transporting the actual ordinary query and modeled input back to
that host preserves the stored scalar radius.
-/
public theorem prepareHostReciprocalObservation_radius (paid : LeafRefinements models tolerance)
    (primitives : LeafPrimitives rows models paid.stage)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SourceQuery refined coordinates assembly (sourceOfHost refined assembly cell host) time unit)
    (ordered : sources.depth ≤ chosenDepth)
    (remote : GeometricApproximation)
    (matched : NamedEquivalent remote.toApproximation.toNamed query.get.geometric.toApproximation.toNamed)
    (remoteStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    let position := coordinates.hostPosition cell host
    let saved := (((models.get cell).get position.1).get position.2.1).2.val
    let payment := paid.get cell position
    (prepareHostReciprocalObservation paid primitives assembly cell host time unit query ordered
      remote matched remoteStart target positive).2.2.val = max (1 + 4 / saved.region.bound) (payment.lower / 4)⁻¹ :=
  (prepareHostWithRadius paid primitives assembly cell host time unit query ordered
    remote matched remoteStart target positive).property

end PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
