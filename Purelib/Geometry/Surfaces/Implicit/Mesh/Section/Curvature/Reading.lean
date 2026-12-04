module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Data.Vector.Dependent.Parallel
import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

/-!
# Finite curvature observations of a checked implicit section mesh

Each face reads the original curved lift of its oriented triangle. A
single retained derivative bank per original leaf serves every
triangle on that leaf. All signed contributions use the same rational
full-turn normalization.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open FaceLift (CurvatureObservation)
open FaceLift.CurvatureObservation (radialWeights radialWeights_nonnegative radialWeights_total)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFinBalanced sumFinBalanced_eq)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation}

/-- The midpoint of the radial square gives one fixed seed for every original face. -/
public def curvatureSeedWeights : Fin 3 → Rational :=
  radialWeights (⟨1 / 2, 1 / 2⟩ : Point Rational)

/-- Use the same fixed radial weights to obtain the original chart of a mesh face. -/
private def curvatureSeed (prepared : Prepared input equation) (index : Fin prepared.flat.faceCount) :
    FaceLift prepared index curvatureSeedWeights := by
  let middle : Point Rational := ⟨1 / 2, 1 / 2⟩
  have inside : QuarterPeriod.span.Contains middle.x := by decide +kernel
  have chordInside : QuarterPeriod.span.Contains middle.y := by decide +kernel
  exact prepared.liftFace index curvatureSeedWeights
    (radialWeights_nonnegative middle inside chordInside) (radialWeights_total middle)

set_option genInjectivity false in
/-- Finite signed readings of all original faces of one checked implicit mesh.

Every face retains its own radial grid and lifted samples. The identity
against the original leaf bank relates both cached derivative orders
to the actual evaluation used for that face.
-/
public structure CurvatureReading (prepared : Prepared input equation) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) where
  /-- The checked closed mesh with the exact original oriented triangles. -/
  mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)
  /-- One cached gradient and Hessian bank for each original partition leaf. -/
  jets : DependentVector (fun leaf : Fin input.partition.leaves.length =>
    Σ first : DerivativeRanges equation (input.partition.leaves.get leaf), PolynomialJet first)
  /-- Each original face's chart and actual signed curvature observation. -/
  faces : DependentVector (fun index : Fin prepared.flat.faceCount =>
    Σ seed : FaceLift prepared index curvatureSeedWeights, CurvatureObservation seed spatialDepth extraDepth quarter)
  /-- Each face observation uses the exact cached derivative data of its original leaf. -/
  usesJet : ∀ index : Fin prepared.flat.faceCount,
    let found := faces.get index
    (⟨found.2.first, found.2.jet⟩ : Σ first : DerivativeRanges equation
      (input.partition.leaves.get (divNat found.1.cell)), PolynomialJet first) =
        jets.get (divNat found.1.cell)
  /-- The retained signed total in full-turn units. -/
  value : Rational
  /-- The value sums the actual face readings in the original mesh order. -/
  value_eq : value = sumFin (fun index : Fin prepared.flat.faceCount => (faces.get index).2.value)

namespace CurvatureReading

variable {depth firstClock : Nat} {quarter : QuarterPeriod.Quadrature}

/-- The original indexed lift and its two retained orders of polynomial derivatives. -/
@[expose] public def faceJet (reading : CurvatureReading prepared depth firstClock quarter)
    (index : Fin prepared.flat.faceCount) :
    Σ seed : FaceLift prepared index curvatureSeedWeights,
      Σ first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)), PolynomialJet first :=
  let found := reading.faces.get index
  ⟨found.1, found.2.first, found.2.jet⟩

end CurvatureReading

/-- Materialize all original indexed faces with a sequential or bounded parallel schedule. -/
private def curvatureFacesWith {size : Nat} {family : Fin size → Type u}
    (jobs : Option Nat) (evaluate : (index : Fin size) → family index) :
    {entries : DependentVector family // entries = DependentVector.ofFn evaluate} :=
  match jobs with
  | none => ⟨DependentVector.ofFn evaluate, rfl⟩
  | some count => ⟨DependentVector.ofFnParallelWith count evaluate, DependentVector.ofFnParallelWith_eq count evaluate⟩

/-- The bounded schedule preserves the same original indexed face spine as a sequential reading. -/
private theorem curvatureFacesWith_eq {size : Nat} {family : Fin size → Type u}
    (jobs : Nat) (evaluate : (index : Fin size) → family index) :
    curvatureFacesWith (some jobs) evaluate = curvatureFacesWith none evaluate :=
  Subtype.ext (DependentVector.ofFnParallelWith_eq jobs evaluate)

/-- Select a sequential or sixteen-job materialization with its whole defining identity. -/
public def curvatureFaces {size : Nat} {family : Fin size → Type u}
    (parallel : Bool) (evaluate : (index : Fin size) → family index) :
    {entries : DependentVector family // entries = DependentVector.ofFn evaluate} :=
  curvatureFacesWith (if parallel then some 16 else none) evaluate

/-- The two curvature schedulers retain the same complete indexed spine. -/
public theorem curvatureFaces_eq {size : Nat} {family : Fin size → Type u}
    (evaluate : (index : Fin size) → family index) :
    curvatureFaces true evaluate = curvatureFaces false evaluate :=
  curvatureFacesWith_eq 16 evaluate

/-- Read one finite grid with either exact scheduler and the same retained original derivative data. -/
private def readCurvatureUsing (prepared : Prepared input equation)
    (mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) (jobs : Option Nat) :
    CurvatureReading prepared spatialDepth extraDepth quarter := by
  let jets := DependentVector.ofFn (fun leaf : Fin input.partition.leaves.length =>
    let first := DerivativeRanges.ofEquation equation (input.partition.leaves.get leaf)
    (⟨first, PolynomialJet.ofRanges first⟩ : Σ first : DerivativeRanges equation
      (input.partition.leaves.get leaf), PolynomialJet first))
  let evaluate := fun index : Fin prepared.flat.faceCount =>
    let seed := prepared.curvatureSeed index
    let saved := jets.get (divNat seed.cell)
    (⟨seed, seed.observeCurvatureWith saved.2 spatialDepth extraDepth quarter⟩ :
      Σ seed : FaceLift prepared index curvatureSeedWeights, CurvatureObservation seed spatialDepth extraDepth quarter)
  let finish (faces : {entries : DependentVector _ // entries = DependentVector.ofFn evaluate}) :
      CurvatureReading prepared spatialDepth extraDepth quarter := by
    let values := fun index : Fin prepared.flat.faceCount => (faces.val.get index).2.value
    let value := sumFinBalanced values
    refine ⟨mesh, jets, faces.val, ?_, value, sumFinBalanced_eq values⟩
    intro index
    rw [faces.property, DependentVector.ofFn_get]
    exact FaceLift.observeCurvatureWith_jet _ _ _ _ _
  exact finish (curvatureFacesWith jobs evaluate)

/-- Read the original curved lifts with the exact checked mesh and the requested finite grids.

The finite result retains each signed observation, including the ambient
polynomial evaluations and bisections used in its curvature calculation.
-/
public def readCurvature (prepared : Prepared input equation)
    (mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) : CurvatureReading prepared spatialDepth extraDepth quarter :=
  prepared.readCurvatureUsing mesh spatialDepth extraDepth quarter none

/-- The signed curvature reading retains the original submitted checked mesh. -/
public theorem readCurvature_mesh (prepared : Prepared input equation)
    (mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) :
    (prepared.readCurvature mesh spatialDepth extraDepth quarter).mesh = mesh :=
  (rfl)

/-- Ordinary readings on the same prepared geometry preserve the original face jets at all requested depths. -/
public theorem readCurvature_faceJet_eq (prepared : Prepared input equation)
    (leftMesh rightMesh : SectionMesh (MeshProposal.ofSource prepared.flat.source))
    (leftDepth leftClock rightDepth rightClock : Nat)
    (leftQuarter rightQuarter : QuarterPeriod.Quadrature) (index : Fin prepared.flat.faceCount) :
    (prepared.readCurvature leftMesh leftDepth leftClock leftQuarter).faceJet index =
      (prepared.readCurvature rightMesh rightDepth rightClock rightQuarter).faceJet index := by
  unfold CurvatureReading.faceJet readCurvature readCurvatureUsing
  dsimp only
  rw [(curvatureFacesWith _ _).property, (curvatureFacesWith _ _).property,
    DependentVector.ofFn_get, DependentVector.ofFn_get, DependentVector.ofFn_get, DependentVector.ofFn_get]
  dsimp only
  let seed := prepared.curvatureSeed index
  let first := DerivativeRanges.ofEquation equation (input.partition.leaves.get (divNat seed.cell))
  let jet := PolynomialJet.ofRanges first
  have left := seed.observeCurvatureWith_jet jet leftDepth leftClock leftQuarter
  have right := seed.observeCurvatureWith_jet jet rightDepth rightClock rightQuarter
  exact congrArg (Sigma.mk seed) (left.trans right.symm)

/-- Read the same original curved lifts with a bounded number of independent jobs.

Each group evaluates a contiguous span of original faces against the shared
original derivative bank. The joined result retains the full sequential
reading, including its exact rational sum and every face observation.
-/
public def readCurvatureParallelWith (prepared : Prepared input equation)
    (mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) (jobs : Nat) : CurvatureReading prepared spatialDepth extraDepth quarter :=
  prepared.readCurvatureUsing mesh spatialDepth extraDepth quarter (some jobs)

/-- Every requested parallel schedule gives the exact sequential reading. -/
public theorem readCurvatureParallelWith_eq (prepared : Prepared input equation)
    (mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) (jobs : Nat) :
    prepared.readCurvatureParallelWith mesh spatialDepth extraDepth quarter jobs =
      prepared.readCurvature mesh spatialDepth extraDepth quarter := by
  unfold readCurvatureParallelWith readCurvature readCurvatureUsing
  dsimp only
  rw [curvatureFacesWith_eq]

/-- Read the same original curved lifts in at most sixteen joined independent groups of faces. -/
public def readCurvatureParallel (prepared : Prepared input equation)
    (mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) : CurvatureReading prepared spatialDepth extraDepth quarter :=
  prepared.readCurvatureParallelWith mesh spatialDepth extraDepth quarter 16

/-- The default parallel curvature reading is the exact sequential reading. -/
public theorem readCurvatureParallel_eq (prepared : Prepared input equation)
    (mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) : prepared.readCurvatureParallel mesh spatialDepth extraDepth quarter =
      prepared.readCurvature mesh spatialDepth extraDepth quarter :=
  prepared.readCurvatureParallelWith_eq mesh spatialDepth extraDepth quarter 16

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
