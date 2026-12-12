module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host.Observation
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Observation.Affine
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Full affine coefficient error at the original ordinary host -/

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
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Fraction.Order
open Curve.RowPolynomials.BoundaryPrimitive (affineCoefficient_gap_le_of_observation)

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

/-- The fixed reciprocal radius of the original host leaf is determined by its saved clearance.

This radius depends on the saved leaf and sheet. It is shared by all
local clocks, reciprocal tolerances, and both actual observation tails.
-/
@[expose] public def hostReciprocalRadius
    (models : LeafModels coordinates sources current start)
    (cell : Fin faces.regulars.length) {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) : Fraction.Rational :=
  let position := coordinates.hostPosition cell host
  let clearance := (((models.get cell).get position.1).get position.2.1).2.val.region.bound
  max (1 + 4 / clearance) (min 1 (clearance / 4) / 4)⁻¹

/-- Bound the complete original reciprocal sum in the fixed host domain. -/
@[expose] public def hostReciprocalVariation (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start)
    (cell : Fin faces.regulars.length) {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) : Fraction.Rational :=
  let position := coordinates.hostPosition cell host
  let saved := (((models.get cell).get position.1).get position.2.1).2.val
  rows.reciprocalVariationBound saved.aligned.domain.2.val (hostReciprocalRadius models cell host)

/-- The fixed host's complete reciprocal row coefficient is nonnegative. -/
public theorem hostReciprocalVariation_nonnegative (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start)
    (cell : Fin faces.regulars.length) {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) : 0 ≤ hostReciprocalVariation rows models cell host := by
  let position := coordinates.hostPosition cell host
  let saved := (((models.get cell).get position.1).get position.2.1).2.val
  let radius := hostReciprocalRadius models cell host
  have cleared : 0 < saved.region.bound := saved.region.positive
  have lower : 0 < min 1 (saved.region.bound / 4) := Basic.lt_min (by decide) (Field.div_pos_direct cleared (by decide))
  have floor : 0 < min 1 (saved.region.bound / 4) / 4 := Field.div_pos_direct lower (by decide)
  have radiusNonnegative : 0 ≤ radius := (Field.inv_pos_direct floor).le.trans (Basic.le_max_right _ _)
  exact rows.reciprocalVariationBound_nonnegative saved.aligned.domain.2.val radius radiusNonnegative

set_option cleanup.letToHave false in
/-- Bound the retained host polynomial times the actual signed tangent at that host clock.

The Model, local affine point and reciprocal comparison are those of
the supplied host and original query. The reciprocal radius and row
slope come from its saved whole-leaf domain and remain fixed.
-/
public theorem host_affineCoefficient_gap_le (paid : LeafRefinements models tolerance)
    (primitives : LeafPrimitives rows models paid.stage)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SourceQuery refined coordinates assembly (sourceOfHost refined assembly cell host) time unit)
    (ordered : sources.depth ≤ chosenDepth)
    (remote : GeometricApproximation) (remoteStart : Nat) (target : Fraction.Rational)
    (observed : HostReciprocalObservation paid primitives assembly cell host time unit query remote remoteStart target)
    (stage : Nat) (later : observed.1.leftIndex ≤ stage) (tangent : Canonical) :
    let read := (refined.mesh cell).vertices.coordinate
    let point := Affine.line (read host.edge.start) (read host.edge.finish - read host.edge.start) time
    let reading := sumFin (fun row => (rows.val row).eval point * (remote.sample stage)⁻¹ ^ (row.val + 1))
    normSq ((primitives.atHost cell host).polynomial.eval point * tangent - reading * tangent) ≤
      hostReciprocalVariation rows models cell host * (2 * (tolerance + target)) * normSq tangent := by
  intro read point reading
  let position := coordinates.hostPosition cell host
  let saved := (((models.get cell).get position.1).get position.2.1).2.val
  let payment := paid.get cell position
  let mixed := primitives.atHost cell host
  have ends := models.host_ends_inside ordered cell host
  have inside : saved.aligned.domain.2.val.Contains point := Box.contains_line ends.1 ends.2 unit
  have modelUpper : normSq (mixed.model.value.eval point) ≤ 1 + 4 / saved.region.bound :=
    mixed.model_normSq_le inside
  have paidGap := affineCoefficient_gap_le_of_observation rows mixed.model.value mixed.polynomial mixed.polynomial_eq
    saved.aligned.domain.2.val point inside (1 + 4 / saved.region.bound) modelUpper payment.1.property.2
    observed stage later tangent
  let allowance (lower : Fraction.Rational) := rows.reciprocalVariationBound saved.aligned.domain.2.val
    (max (1 + 4 / saved.region.bound) (lower / 4)⁻¹) * (2 * (tolerance + target)) * normSq tangent
  exact paidGap.trans_eq (congrArg allowance payment.1.property.1)

end PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
