module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Request
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

/-!
# Finite requested curvature of a closed polynomial level set

Generate the actual section from the given rational box and equation.
Only a checked closed triangulation contributes an Euler count. Its
original curved lifts supply the signed curvature observation at the
selected finite grids.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

namespace MeshProposal.Preparation

variable {ambientCount faceCount : Nat} {values : Fin ambientCount → Rational}
  {source : Fin faceCount → Fin 3 → EdgeRoot values} {proposal : MeshProposal source}

/-- Read the original certified closed mesh when the assembly actually succeeded. -/
public def readyMesh? (attempt : Preparation proposal) : Option (SectionMesh proposal) :=
  match attempt with
  | .ready mesh => some mesh
  | _ => none

/-- Finding a ready mesh identifies the complete original assembly outcome. -/
private theorem readyMesh_eq (attempt : Preparation proposal) (mesh : SectionMesh proposal)
    (same : attempt.readyMesh? = some mesh) : attempt = .ready mesh := by
  cases attempt
  case ready original =>
    change some original = some mesh at same
    cases same
    rfl
  all_goals cases same

end MeshProposal.Preparation

namespace SectionInput

variable {box : Box} {equation : Sparse Rational 3} {depth : Nat}

/-- Read the checked section input and preparation directly from the actual generated outcome. -/
public def GeometryOutcome.prepared? (attempt : GeometryOutcome box equation depth) :
    Option ((chosen : SectionInput box) × Prepared chosen equation) :=
  match attempt with
  | .sections _ _ grid (.prepared prepared) =>
    some ⟨ofPerturbed grid (BoundaryPartition.bisect box (Box.Partition.roundSchedule depth)), prepared⟩
  | _ => none

set_option genInjectivity false in
/-- The five finite capacities of a closed polynomial curvature attempt. -/
public structure CurvatureBudget where
  /-- Number of regular midpoint rounds in the original box and boundary. -/
  geometryDepth : Nat
  /-- Optional capacity of the original simplex coefficient inspection. -/
  simplexBudget : Option Nat
  /-- Depth of the actual radial quadrature grid on each retained face. -/
  spatialDepth : Nat
  /-- Extra bracket depth beyond that required by each original sample. -/
  extraDepth : Nat
  /-- Depth of the shared rational quarter-period quadrature. -/
  quarterDepth : Nat

namespace CurvatureBudget

/-- A bounded two-round geometry attempt with the original coarse curvature grids. -/
public def default : CurvatureBudget := ⟨2, some 80, 0, 0, 4⟩

/-- Build the common rational period grid at the selected finite depth. -/
public def quarter (budget : CurvatureBudget) : QuarterPeriod.Quadrature :=
  QuarterPeriod.Quadrature.build budget.quarterDepth

end CurvatureBudget

set_option genInjectivity false in
/-- Continue from the retained geometry only through actual closed topology and the original finite check.

Each stage retains its original input and result. A stopped geometry or
triangulation preserves the responsible full typed inspection, while a
reading carries the unchanged paid or inconclusive Euler comparison.
-/
public inductive CurvatureProgress (budget : CurvatureBudget) (request : Request)
    (geometry : GeometryOutcome box equation budget.geometryDepth) where
  /-- The retained generated geometry did not produce a checked section bank. -/
  | geometryStopped (stopped : geometry.prepared? = none)
  /-- The original prepared section did not assemble a checked closed mesh. -/
  | meshStopped
      (selected : (chosen : SectionInput box) × Prepared chosen equation)
      (original : geometry.prepared? = some selected)
      (assembly : MeshProposal.Preparation (MeshProposal.ofSource selected.2.flat.source))
      (assembly_eq : assembly = selected.2.triangulate)
      (stopped : assembly.readyMesh? = none)
  /-- The original finite curvature and Euler comparison on the same checked closed mesh. -/
  | reading
      (selected : (chosen : SectionInput box) × Prepared chosen equation)
      (original : geometry.prepared? = some selected)
      (result : Prepared.CurvatureReading selected.2 budget.spatialDepth budget.extraDepth budget.quarter)
      (mesh_eq : selected.2.triangulate = .ready result.mesh)
      (reading_eq : result = selected.2.readCurvature result.mesh budget.spatialDepth budget.extraDepth budget.quarter)
      (comparison : result.EulerOutcome request)
      (comparison_eq : comparison = result.checkEuler request)

set_option genInjectivity false in
/-- A complete bounded original-geometry attempt and the stage at which it finished. -/
public structure CurvatureAttempt (box : Box) (equation : Sparse Rational 3) (budget : CurvatureBudget)
    (request : Request) where
  /-- The actual generated subdivision, sections and any unresolved condition. -/
  geometry : GeometryOutcome box equation budget.geometryDepth
  /-- This is the original finite geometry attempt at the selected capacities. -/
  geometry_eq : geometry = prepareGeometry box equation budget.geometryDepth budget.simplexBudget
  /-- The original topology or signed comparison reached by this same geometry. -/
  progress : CurvatureProgress budget request geometry

/-- Run the original finite section, closed assembly and signed curvature comparison in order. -/
private def readPrepared (budget : CurvatureBudget) (request : Request)
    (geometry : GeometryOutcome box equation budget.geometryDepth) :
    CurvatureProgress budget request geometry :=
  match found : geometry.prepared? with
  | none => .geometryStopped found
  | some selected =>
    let prepared := selected.2
    let assembly := prepared.triangulate
    match ready : assembly.readyMesh? with
    | none => .meshStopped selected found assembly rfl ready
    | some mesh =>
      let quarter := budget.quarter
      let result := prepared.readCurvatureParallel mesh budget.spatialDepth budget.extraDepth quarter
      have sequential : result = prepared.readCurvature mesh budget.spatialDepth budget.extraDepth quarter :=
        prepared.readCurvatureParallel_eq mesh budget.spatialDepth budget.extraDepth quarter
      have same : result.mesh = mesh :=
        (congrArg (fun saved => saved.mesh) sequential).trans
          (prepared.readCurvature_mesh mesh budget.spatialDepth budget.extraDepth quarter)
      let comparison := result.checkEuler request
      .reading selected found result
        ((MeshProposal.Preparation.readyMesh_eq assembly mesh ready).trans
          (congrArg MeshProposal.Preparation.ready same.symm))
        (sequential.trans (congrArg (fun original =>
          prepared.readCurvature original budget.spatialDepth budget.extraDepth quarter) same.symm))
        comparison rfl

/-- Read one finite signed curvature request from a rational box and its original polynomial equation.

The finite budget chooses the geometry and observation grids. Geometry
and topology failures retain the original attempted check. When reading
is reached, payment compares its signed rational observation with the
Euler count of its own checked mesh.
-/
public def readRequested (box : Box) (equation : Sparse Rational 3) (request : Request)
    (budget : CurvatureBudget := CurvatureBudget.default) : CurvatureAttempt box equation budget request :=
  let geometry := prepareGeometry box equation budget.geometryDepth budget.simplexBudget
  ⟨geometry, rfl, readPrepared budget request geometry⟩

end SectionInput

end Purelib.Geometry.Surfaces.Implicit
