module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent
public import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Comparison
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.LinearAlgebra.Coordinates3.Vector.Rational
import Purelib.Tactic.Ring

/-! # Exact returns through nested original implicit fibers -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetrahedronFiber
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {leftProposal : MeshProposal left.flat.source} {rightProposal : MeshProposal right.flat.source}
  {leftMesh : SectionMesh leftProposal} {rightMesh : SectionMesh rightProposal}
  {index : Fin left.flat.faceCount} {weights : Fin 3 → Rational} {depth : Nat}
  {seed : FaceLift left index weights}

/-- Read one original endpoint of the target location without lifting a second time. -/
@[expose] public def targetEndpoint (step : Transition leftMesh rightMesh seed depth) (endpoint : Fin 2) :
    Vector3 Rational :=
  let original := step.target.original
  let fiber := original.tetrahedron.barycentric.fiber original.readings.label original.mixed
  let vertices := (rightInput.partition.leaves.get original.leaf).tetrahedronVertices original.tetrahedron.index
  Fin.cases (fiber.first.position vertices) (fun _ => fiber.last.position vertices) endpoint

/-- The corresponding proposed source clock fits the exact original target endpoint. -/
@[expose] public def EndpointFits (step : Transition leftMesh rightMesh seed depth)
    (clocks : Rational × Rational) (endpoint : Fin 2) : Prop :=
  let time : Rational := Fin.cases clocks.1 (fun _ => clocks.2) endpoint
  let first := seed.fiber.first.position seed.vertices
  let last := seed.fiber.last.position seed.vertices
  0 ≤ time ∧ time ≤ 1 ∧
    Vector3.add (first.scale (1 - time)) (last.scale time) = step.targetEndpoint endpoint

/-- Compare the two bounds and all three original spatial coordinates. -/
public instance (step : Transition leftMesh rightMesh seed depth) (clocks : Rational × Rational)
    (endpoint : Fin 2) : Decidable (step.EndpointFits clocks endpoint) := by
  unfold EndpointFits
  infer_instance

/-- Compute and check the two target endpoints' candidate clocks on the original source fiber.

Orthogonal projection computes one rational clock per original endpoint.
The retained check uses the full spatial equations and interval bounds.
It reports which original endpoint failed and retains both attempted clocks.
-/
public def checkFiberNesting (step : Transition leftMesh rightMesh seed depth) :
    (clocks : Rational × Rational) × Check (step.EndpointFits clocks) :=
  let first := seed.fiber.first.position seed.vertices
  let direction := (seed.fiber.last.position seed.vertices).sub first
  let q := direction.quadrance
  let clock := fun endpoint => (((step.targetEndpoint endpoint).sub first).dot direction) / q
  let clocks := (clock 0, clock 1)
  ⟨clocks, Check.check (step.EndpointFits clocks)⟩

/-- The two original physical endpoints have different strict polynomial signs. -/
private theorem sourceEndpoints_ne (seed : FaceLift left index weights) :
    seed.fiber.last.position seed.vertices ≠ seed.fiber.first.position seed.vertices := by
  intro same
  have negative : spatialEval equation (seed.fiber.first.position seed.vertices) < 0 :=
    seed.admitted.faceSigns.negative seed.fiber.first seed.fiber.first_off
  have positive : 0 < spatialEval equation (seed.fiber.last.position seed.vertices) :=
    seed.admitted.faceSigns.positive seed.fiber.last seed.fiber.last_off
  rw [same] at positive
  exact negative.2 positive.le

/-- Orthogonal projection recovers any clock already realized by an original endpoint. -/
private theorem endpointClock_eq (step : Transition leftMesh rightMesh seed depth)
    (clocks : Rational × Rational) (endpoint : Fin 2) (fits : step.EndpointFits clocks endpoint) :
    let first := seed.fiber.first.position seed.vertices
    let last := seed.fiber.last.position seed.vertices
    let direction := last.sub first
    (((step.targetEndpoint endpoint).sub first).dot direction) / direction.quadrance =
      Fin.cases clocks.1 (fun _ => clocks.2) endpoint := by
  let first := seed.fiber.first.position seed.vertices
  let last := seed.fiber.last.position seed.vertices
  let direction := last.sub first
  let time : Rational := Fin.cases clocks.1 (fun _ => clocks.2) endpoint
  have onSegment : Vector3.add (first.scale (1 - time)) (last.scale time) = step.targetEndpoint endpoint := fits.2.2
  have directionNonzero : direction ≠ ⟨0, 0, 0⟩ := by
    intro zero
    apply sourceEndpoints_ne seed
    have read {a b : Rational} (difference : a - b = 0) : a = b := by
      calc
        a = (a - b) + b := by ring1
        _ = b := by rw [difference, zero_add]
    exact Vector3.ext (read (congrArg Vector3.t zero)) (read (congrArg Vector3.r zero))
      (read (congrArg Vector3.s zero))
  have nonzero := (Vector3.Rational.quadrance_pos direction directionNonzero).ne'
  change (((step.targetEndpoint endpoint).sub first).dot direction) / direction.quadrance = time
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, ← onSegment]
  dsimp only [direction, Vector3.add, Vector3.scale, Vector3.sub, Vector3.dot, Vector3.quadrance]
  ring1

/-- If both original endpoints fit, their displayed clocks are exactly the automatically computed clocks. -/
public theorem checkFiberNesting_clocks_eq (step : Transition leftMesh rightMesh seed depth)
    (clocks : Rational × Rational) (nested : ∀ endpoint, step.EndpointFits clocks endpoint) :
    step.checkFiberNesting.1 = clocks :=
  Prod.ext (endpointClock_eq step clocks 0 (nested 0)) (endpointClock_eq step clocks 1 (nested 1))

/-- A failed endpoint check rules out a pair of clocks placing both actual endpoints on the source segment. -/
public theorem not_nested_of_failedEndpoint (step : Transition leftMesh rightMesh seed depth)
    (endpoint : Fin 2) (failed : ¬ step.EndpointFits step.checkFiberNesting.1 endpoint) :
    ¬ ∃ clocks, ∀ side, step.EndpointFits clocks side := by
  rintro ⟨clocks, nested⟩
  exact failed ((step.checkFiberNesting_clocks_eq clocks nested).symm ▸ nested endpoint)

/-- Every covered return on a checked nested fiber recovers the exact source linear point.

The two checked endpoint clocks give the affine clock change for every
target sample. This retains the original sampled point and its actual
target frame, including incident tetrahedral ties in the source locator.
-/
public theorem return_linearPosition_of_nesting (step : Transition leftMesh rightMesh seed depth)
    {returnDepth : Nat} (returned : Transition rightMesh leftMesh step.target.lift returnDepth)
    {clocks : Rational × Rational} (nested : ∀ endpoint, step.EndpointFits clocks endpoint) :
    left.linearPosition returned.target.index returned.target.coordinates.val = left.linearPosition index weights := by
  let sample := returned.sample
  let time := sample.bracket.interval.lower
  let baseFirst := seed.fiber.first.position seed.vertices
  let baseLast := seed.fiber.last.position seed.vertices
  have first : 0 ≤ clocks.1 ∧ clocks.1 ≤ 1 ∧
      Vector3.add (baseFirst.scale (1 - clocks.1)) (baseLast.scale clocks.1) = step.targetEndpoint 0 := nested 0
  have last : 0 ≤ clocks.2 ∧ clocks.2 ≤ 1 ∧
      Vector3.add (baseFirst.scale (1 - clocks.2)) (baseLast.scale clocks.2) = step.targetEndpoint 1 := nested 1
  let clock := (1 - time) * clocks.1 + time * clocks.2
  have complement := Arithmetic.sub_nonneg_direct sample.clock.2
  have lower : 0 ≤ clock := by
    have both := Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct complement first.1)
      (Arithmetic.mul_nonneg_direct sample.clock.1 last.1)
    rw [show (0 : Rational) + 0 = 0 by ring1] at both
    exact both
  have upper : clock ≤ 1 := by
    have scaled := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct first.2.1 complement)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct last.2.1 sample.clock.1)
    exact scaled.trans_eq (by ring1)
  have liftedEndpoints := step.target.fiber_positions_eq
  have physical : (seed.fiber.atTime clock lower upper).position seed.vertices = sample.position := by
    have target := sample.position_eq_fiber
    rw [TetrahedronFiber.atTime_position, ← liftedEndpoints.1, ← liftedEndpoints.2] at target
    change sample.position =
      Vector3.add ((step.targetEndpoint 0).scale (1 - time)) ((step.targetEndpoint 1).scale time) at target
    rw [TetrahedronFiber.atTime_position, target, ← first.2.2, ← last.2.2]
    apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale, clock] <;> ring1
  have original := seed.locateNearFace_linearPosition_atTime clock lower upper (physical.trans sample.position_eq)
    sample.inside (sample.value_eq ▸ returned.covered)
  exact (congrArg (fun located : LocatedFace left sample.point =>
    left.linearPosition located.index located.coordinates.val) returned.target_eq).trans original

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition
