module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Height.Inspection
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Height.Direction
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Partition
import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.Center
meta import Purelib.Elab.ConstructiveInjectivity

/-! An exact Gauss-map census on the original generated rational section mesh. -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open GaussMap (chartEquation chartPartition chartPoint NormalEquations)
open GaussMap.Census (NamedScan)
open GaussMap.Census.Named
open PolynomialSystem.Contraction (CenterProposal)

variable {box : Box} {equation : Sparse Rational 3} {input : SectionInput box}

namespace Prepared

set_option genInjectivity false in
/-- The finite direction selection and, when it succeeds, the original leaf and height checks. -/
public inductive GaussInspection (prepared : Prepared input equation)
    (mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)) (axis : Fin 3)
    (target : RayBox) (spatialDepth : Nat) : Type 1 where
  /-- No nondegenerate target ray direction was found for the mesh vertices. -/
  | degenerate (failed : ¬ (target.xLower < target.xUpper ∧ target.yLower < target.yUpper))
  /-- Two distinct mesh vertices coincided in the projected height direction. -/
  | coincident (first last : Fin (MeshProposal.ofSource prepared.flat.source).vertexCount)
      (different : first ≠ last)
      (equal : chartPoint axis (prepared.meshVertexPosition (MeshProposal.ofSource prepared.flat.source) first) =
        chartPoint axis (prepared.meshVertexPosition (MeshProposal.ofSource prepared.flat.source) last))
  /-- A separated rational direction carries its original leaf scan and height inspection. -/
  | separated
      (selected : HeightDirection.Selected target
        (fun vertex =>
          chartPoint axis (prepared.meshVertexPosition (MeshProposal.ofSource prepared.flat.source) vertex)))
      (scan : NamedScan (NormalEquations.build (chartEquation axis equation) selected.ray)
        (chartPartition axis (Box.Partition.bisect (Box.Partition.roundSchedule spatialDepth) box)).partition)
      (height : NamedScan.HeightInspection scan mesh.orders
        (fun vertex =>
          chartPoint axis (prepared.meshVertexPosition (MeshProposal.ofSource prepared.flat.source) vertex)))

constructive_injectivity GaussInspection

/-- Select a rational ray and check its entire displayed census on the original indexed mesh. -/
public def inspectGaussDegree (prepared : Prepared input equation)
    (mesh : SectionMesh (MeshProposal.ofSource prepared.flat.source)) (axis : Fin 3)
    (target : RayBox) (spatialDepth : Nat) : prepared.GaussInspection mesh axis target spatialDepth := by
  let proposal := MeshProposal.ofSource prepared.flat.source
  let points := fun vertex => chartPoint axis (prepared.meshVertexPosition proposal vertex)
  let partition := (chartPartition axis (Box.Partition.bisect (Box.Partition.roundSchedule spatialDepth) box)).partition
  match HeightDirection.inspect target points with
  | .degenerate failed => exact .degenerate failed
  | .coincident first last different equal => exact .coincident first last different equal
  | .separated selected =>
    let system := NormalEquations.build (chartEquation axis equation) selected.ray
    let scan := NamedScan.inspect system partition fun index =>
      (CenterProposal.build system.rows (partition.leaves.get index)).attempt?
    exact .separated selected scan (scan.inspectHeight mesh.orders points true)

end Prepared

variable {depth : Nat}

set_option genInjectivity false in
/-- The stage reached by the original geometry and exact degree attempt. -/
public inductive GaussDegreeProgress (geometry : GeometryOutcome box equation depth)
    (axis : Fin 3) (target : RayBox) (spatialDepth : Nat) where
  /-- The original geometry did not yield a checked section. -/
  | geometryStopped (failed : geometry.prepared? = none)
  /-- The original section was obtained, but its mesh did not assemble. -/
  | meshStopped (selected : (chosen : SectionInput box) × Prepared chosen equation)
      (original : geometry.prepared? = some selected)
      (failed : selected.2.triangulate.readyMesh? = none)
  /-- The original assembled mesh carries its exact direction and census inspection. -/
  | inspected (selected : (chosen : SectionInput box) × Prepared chosen equation)
      (original : geometry.prepared? = some selected)
      (mesh : SectionMesh (MeshProposal.ofSource selected.2.flat.source))
      (assembled : selected.2.triangulate.readyMesh? = some mesh)
      (inspection : selected.2.GaussInspection mesh axis target spatialDepth)

constructive_injectivity GaussDegreeProgress

set_option genInjectivity false in
/-- The combined geometry preparation and Gauss-degree inspection outcome. -/
public structure GaussDegreeOutcome (box : Box) (equation : Sparse Rational 3) (axis : Fin 3)
    (target : RayBox) (depth spatialDepth : Nat) where
  /-- The original rational geometry preparation outcome. -/
  geometry : GeometryOutcome box equation depth
  /-- The stage reached by mesh assembly and exact Gauss-degree inspection. -/
  progress : GaussDegreeProgress geometry axis target spatialDepth

constructive_injectivity GaussDegreeOutcome

/-- Inspect an exact Gauss degree from the displayed polynomial and finite geometry budgets. -/
public def inspectGaussDegree (box : Box) (equation : Sparse Rational 3) (axis : Fin 3)
    (target : RayBox) (depth spatialDepth : Nat) (simplexBudget : Option Nat := none) :
    GaussDegreeOutcome box equation axis target depth spatialDepth := by
  let geometry := prepareGeometry box equation depth simplexBudget
  refine ⟨geometry, ?_⟩
  match found : geometry.prepared? with
  | none => exact .geometryStopped found
  | some selected =>
    match ready : selected.2.triangulate.readyMesh? with
    | none => exact .meshStopped selected found ready
    | some mesh =>
      exact .inspected selected found mesh ready (selected.2.inspectGaussDegree mesh axis target spatialDepth)

end Purelib.Geometry.Surfaces.Implicit.SectionInput
