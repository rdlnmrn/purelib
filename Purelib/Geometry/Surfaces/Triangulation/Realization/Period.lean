module

public import Purelib.Geometry.Surfaces.Triangulation.Realization
public import Purelib.Geometry.Surfaces.Triangulation.Face.Period
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source
public import Purelib.Approximation.Gaussian.Observation.Transcript
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Rationally observed vertex contributions of an intrinsic triangle realization -/

namespace Purelib.Geometry.Surfaces.Triangulation.Realization

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Data renaming Vector → VectorData
open Purelib.Topology.Polygon
open Purelib.Integration
open Purelib.Topology.Surface.Triangulation (Corner CornerEnumeration Gluing LinkOrder Manifold)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {surface : Manifold gluing orders} {inputs : VectorData FaceData faceCount}

/-- The original triangulation retains one prepared positive-period corner bank per intrinsic face. -/
public abbrev CornerReadings (saved : Realization surface inputs) :=
  DependentVector fun face => (saved.face face).PeriodCorners

/-- Select an original corner's normalized source from its independently prepared face period. -/
@[expose] public def CornerReadings.head {saved : Realization surface inputs} (corners : CornerReadings saved)
    (corner : Corner owner) : CoherentNamed :=
  (corners.get corner.face).head corner.position

/-- The exact half-turn channel defining the original vertex contributions. -/
@[expose] public def halfUnit : CoherentNamed := CoherentNamed.Coherence.exact (1 / 2)

set_option genInjectivity false in
/-- The original face-period preparation, every vertex contribution and their total, with exact Euler comparison.

Each source is assembled from the same original normalized corner
occurrences and actual original vertex links. The total is the sum of
the original vertex contributions.
-/
public structure Readings (saved : Realization surface inputs) where
  /-- The determinant-local periods and angles of the actual original intrinsic triangles. -/
  corners : CornerReadings saved
  /-- The original vertex source bank, its actual total fold and its certified Euler comparison. -/
  sums : Expression.Source.VertexReadings (realization := saved.bank) (orders := orders)
    halfUnit corners.head

/-- Construct one normalized source for each original vertex and the same actual whole contribution.

Each triangle pays its own determinant period at the supplied request. The
actual original incidence then orders the corner occurrences into closed-link defects or boundary contributions.
-/
public def readings (saved : Realization surface inputs) (request : CertifiedProgram.Request) : Readings saved := by
  let corners : CornerReadings saved := DependentVector.ofFn fun face => (saved.face face).periodCorners
    request
  let heads := corners.head
  have halfMeaning : NamedEquivalent halfUnit.name (CoherentNamed.Coherence.exact (1 / 2)).name :=
    Equivalence.Equivalent.refl _
  have faceMeaning (face : Fin faceCount) :
      NamedEquivalent (CoherentNamed.add (CoherentNamed.add (heads ⟨face, 0⟩) (heads ⟨face, 1⟩))
        (heads ⟨face, 2⟩)).name (CoherentNamed.Coherence.exact (1 / 2)).name :=
    (corners.get face).half_unit
  let enumeration := CornerEnumeration.ofManifold surface
  let views := fun corner => GeometricApproximation.ofNamed (heads corner).name
  let blocks := (List.ofFn (fun face : Fin faceCount => face)).flatMap
    (Corner.faceEnumeration owner)
  let sums := Expression.Source.vertexReadings (realization := saved.bank) (halfUnit := halfUnit)
    (heads := heads) halfMeaning faceMeaning enumeration views (fun _ => rfl)
    (Additive.Sum.sumList (enumeration.vertices.map heads)) (Additive.Sum.sumList (blocks.map heads))
    (Additive.Sum.geometricList (enumeration.vertices.map views)) (Additive.Sum.geometricList (blocks.map views))
    rfl rfl rfl rfl
  exact ⟨corners, sums⟩

namespace Readings

variable {saved : Realization surface inputs}

/-- The contribution source at an actual original vertex, normalized to revolutions. -/
@[expose] public def vertex (value : Readings saved) (index : Fin vertexCount) : CoherentNamed :=
  value.sums.vertices index

/-- The actual finite arithmetic fold of the original vertex contribution sources. -/
@[expose] public def total (value : Readings saved) : CoherentNamed :=
  value.sums.reading

/-- Every vertex source is the actual link contribution expression of the original face corners. -/
public theorem vertex_eq (value : Readings saved) (index : Fin vertexCount) :
    value.vertex index = Expression.sourceReading (realization := saved.bank) halfUnit value.corners.head
      (Expression.vertexContribution (orders := orders) index) :=
  value.sums.vertices_eq index

/-- The whole source sums the same individual original vertex contribution sources in original vertex order. -/
public theorem total_eq (value : Readings saved) :
    value.total = Additive.Sum.sumList (List.ofFn value.vertex) :=
  value.sums.reading_fold_eq

/-- The actual total vertex contribution has the finite operational value of the independently counted Euler integer. -/
@[expose] public def euler (value : Readings saved) :
    NamedEquivalent value.total.name (CoherentNamed.Coherence.exact (owner.eulerCharacteristic :
      Canonical)).name :=
  value.sums.meaning

/-- Request a finite enclosure of the actual normalized contribution at the original vertex. -/
public def observeVertex (value : Readings saved) (vertex : Fin vertexCount) (request : Observation.Request) :
    Enclosure.Ball :=
  let name := (value.vertex vertex).name
  Observation.Source.answer name.process name.state (Observation.Question.initial request)

/-- The selected vertex source pays the original squared-error request. -/
public theorem observeVertex_accurate (value : Readings saved) (vertex : Fin vertexCount)
    (request : Observation.Request) : (value.observeVertex vertex request).radiusSq < request.targetSq :=
  Observation.Source.answer_accurate _ _ _

/-- Compute an actual rational Gaussian sample of the vertex contribution fold at the requested Euler accuracy.

The original fold selects its own finite sampling index. A later Euler
comparison appears only in the proof, where the original tail allowance
transfers the payment back to the displayed sample.
-/
public def observeTotal (value : Readings saved) (request : Observation.Request) :
    {sample : Canonical //
      Norm.Basic.normSq (sample - (owner.eulerCharacteristic : Canonical)) < request.targetSq} := by
  let samples := Name.Sampling.approximation value.total.name
  let allowance := request.targetSq / 4
  have positive : 0 < allowance := Fraction.Order.Field.div_pos_direct request.positive (by decide)
  let stage := samples.refineIndex 0 allowance positive
  refine ⟨samples.sample stage, ?_⟩
  let comparison := value.euler.compare stage 0 allowance positive
  let later := samples.sample comparison.leftIndex
  have retained : Norm.Basic.normSq (samples.sample stage - later) < allowance := by
    rw [Norm.Bounds.normSq_sub_symm]
    exact (samples.later_close comparison.left_ge).trans_lt (samples.refineIndex_accurate 0 allowance positive)
  have paid : Norm.Basic.normSq (later - (owner.eulerCharacteristic : Canonical)) < allowance :=
    comparison.close (Nat.le_refl _) (Nat.le_refl _)
  have scaled := Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Fraction.Rational) < 2)
    (Fraction.Order.Arithmetic.add_lt_add_direct retained paid)
  have budget : 2 * (allowance + allowance) = request.targetSq := by
    calc
      2 * (allowance + allowance) = allowance * 4 := by ring1
      _ = request.targetSq := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  exact (Norm.Bounds.normSq_sub_le_via (samples.sample stage) later _).trans_lt (scaled.trans_eq budget)

end Readings
end Purelib.Geometry.Surfaces.Triangulation.Realization
