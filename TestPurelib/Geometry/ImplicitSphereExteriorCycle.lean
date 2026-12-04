module

public import Purelib.Examples.Geometry.Sphere.ShellMesh
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior.Cycle.Region
import Purelib.Data.Fin.Check
import Purelib.System.IO
import Purelib.Topology.Surface.Triangulation.FaceRegion.Excision
import Purelib.Topology.Surface.Triangulation.FaceRegion.Selection

namespace TestPurelib.Geometry.ImplicitSphereExteriorCycle

open Purelib.Data.Fin (Check)
open Purelib.Examples.Geometry.Sphere.ShellMesh (domain input activeRefinedInput)
open Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit (MeshProposal SectionInput SectionMesh)
open Purelib.Geometry.Surfaces.Implicit.SectionInput (Prepared)
open Purelib.System.IO (println)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Triangulation (RegionProposal)
open Purelib.Topology.Surface.Triangulation.RegionProposal (Excision Selection checkExcision select)

/-- Read the original paired-edge bank with the proposed bounded indices and actual original orientations. -/
private def site {box : Purelib.Geometry.Space.Box} {source : SectionInput box}
    {prepared : Prepared source equation} {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    {extra : Nat} (indices : Fin (extra + 1) → Nat) (sides : Fin (extra + 1) → Bool) :
    IO (Fin (extra + 1) → Occurrence mesh) :=
  match Check.check (fun i => indices i < mesh.owner.internalEdges.length) with
  | .invalid i _ => throw (IO.userError s!"Original paired cell {indices i} is outside its retained bank.")
  | .valid indicesFit => pure (fun i => (⟨indices i, indicesFit i⟩, sides i))

/-- Report the first exact failed original cycle obligation. -/
private def accept {box : Purelib.Geometry.Space.Box} {source : SectionInput box}
    {prepared : Prepared source equation} {proposal : MeshProposal prepared.flat.source}
    {extra : Nat} {mesh : SectionMesh proposal} {leaves : List Nat}
    {entries : Fin (extra + 1) → Occurrence mesh} {names : Fin (extra + 1) → Fin 11}
    (result : CycleCheck mesh leaves entries names) : IO (PLift (Cycle mesh leaves entries names)) :=
  match result with
  | .side i _ => throw (IO.userError s!"Original boundary pair {(entries i).1.val} has an invalid carrier.")
  | .openEnd i _ => throw (IO.userError s!"Original boundary pair {(entries i).1.val} has an open end.")
  | .omitted i _ => throw (IO.userError s!"Original exterior pair {i.val} is missing from the proposed cycle.")
  | .checked found => pure ⟨found⟩

/-- Convert proposed original labels to bounded labels without changing their order or values. -/
private def bounded {n size : Nat} (labels : Fin n → Nat) : IO (Fin n → Fin size) :=
  match Check.check (fun i => labels i < size) with
  | .invalid i _ => throw (IO.userError s!"Original region label {labels i} is outside its bank.")
  | .valid fit => pure (fun i => ⟨labels i, fit i⟩)

set_option genInjectivity false in
/-- A verified original local triangulation together with its exact complete directed boundary check. -/
private structure MatchedRegion {box : Purelib.Geometry.Space.Box} {source : SectionInput box}
    {prepared : Prepared source equation} {proposal : MeshProposal prepared.flat.source}
    {mesh : SectionMesh proposal} {leaves : List Nat} {extra : Nat}
    {entries : Fin (extra + 1) → Occurrence mesh} {names : Fin (extra + 1) → Fin 11}
    (cycle : Cycle mesh leaves entries names) (vertices faces : Nat) where
  /-- The exact original face and vertex label banks. -/
  proposal : RegionProposal mesh.owner vertices faces
  /-- The certified extraction reads the same original region. -/
  saved : proposal.Accepted (Part mesh leaves)
  /-- Its complete boundary matches the original directed exterior. -/
  boundary : RegionBoundary saved cycle

/-- Extract and check the original local face region and its complete selected exterior. -/
private def extract {box : Purelib.Geometry.Space.Box} {source : SectionInput box}
    {prepared : Prepared source equation} {proposal : MeshProposal prepared.flat.source}
    {mesh : SectionMesh proposal} {leaves : List Nat} {extra v f : Nat}
    {entries : Fin (extra + 1) → Occurrence mesh} {names : Fin (extra + 1) → Fin 11}
    (cycle : Cycle mesh leaves entries names) (vertices : Fin v → Nat) (faces : Fin f → Nat)
    (triangles : Fin f → OrientedTriangle v) : IO (MatchedRegion cycle v f) := do
  let vertex ← bounded vertices
  let face ← bounded faces
  let region : RegionProposal mesh.owner v f := ⟨vertex, face, triangles⟩
  match region.check (Part mesh leaves) with
  | .vertex i _ => throw (IO.userError s!"Repeated original vertex label at local index {i.val}.")
  | .face i _ => throw (IO.userError s!"Repeated original face label at local index {i.val}.")
  | .outside i _ => throw (IO.userError s!"Original face {faces i} is outside the requested region.")
  | .readback i _ => throw (IO.userError s!"Original oriented face {faces i} failed exact compact readback.")
  | .absent i _ => throw (IO.userError s!"The compact region omitted original face {i.val}.")
  | .unused i _ => throw (IO.userError s!"No original selected face uses vertex {vertices i}.")
  | .accepted saved =>
    match checkRegionBoundary saved cycle with
    | .length _ => throw (IO.userError "The original region cycle and local incidence have different lengths.")
    | .extraEdge i _ => throw (IO.userError s!"The compact boundary edge {i.val} has no original pair.")
    | .missing i _ => throw (IO.userError s!"Original cycle position {i.val} is absent from the compact region.")
    | .matched matched => pure ⟨region, saved, matched⟩

set_option genInjectivity false in
/-- The exact original region and its automatically selected complement excise the same directed seam. -/
private structure VerifiedSplit {box : Purelib.Geometry.Space.Box} {source : SectionInput box}
    {prepared : Prepared source equation} {proposal : MeshProposal prepared.flat.source} {mesh : SectionMesh proposal}
    {leaves : List Nat} {extra v f : Nat} {entries : Fin (extra + 1) → Occurrence mesh}
    {names : Fin (extra + 1) → Fin 11} {cycle : Cycle mesh leaves entries names}
    (inside : MatchedRegion cycle v f) where
  /-- Every other original face is extracted according to the exact complementary selection. -/
  exterior : Selection mesh.owner (fun face => ¬ Part mesh leaves face)
  /-- The two extracted owners share exactly the original directed cycle. -/
  cut : Excision mesh.manifold.incidence inside.saved exterior.accepted entries

/-- Check the same original seam against the automatically extracted complementary region. -/
private def checkSplit {box : Purelib.Geometry.Space.Box} {source : SectionInput box}
    {prepared : Prepared source equation} {proposal : MeshProposal prepared.flat.source} {mesh : SectionMesh proposal}
    {leaves : List Nat} {extra v f : Nat} {entries : Fin (extra + 1) → Occurrence mesh}
    {names : Fin (extra + 1) → Fin 11} {cycle : Cycle mesh leaves entries names}
    (inside : MatchedRegion cycle v f) : IO (VerifiedSplit inside) := do
  let exterior := select mesh.owner (fun face => ¬ Part mesh leaves face)
  match checkExcision mesh.manifold.incidence inside.saved exterior.accepted entries with
  | .boundary _ => throw (IO.userError "The original whole mesh in the excision was not closed.")
  | .directed index _ => throw (IO.userError s!"The original directed seam failed at position {index.val}.")
  | .omitted index _ => throw (IO.userError s!"The excision omitted original paired cell {index.val}.")
  | .vertex index _ => throw (IO.userError s!"Original vertex {index.val} failed the exact seam overlap check.")
  | .firstBoundary _ => throw (IO.userError "The selected local region failed the original seam check.")
  | .lastBoundary _ => throw (IO.userError "The selected complement failed the original opposite seam check.")
  | .verified cut => pure ⟨exterior, cut⟩

/-- The four original coarse faces in their proposed compact geometric label bank. -/
private def coarseTriangles (face : Fin 4) : OrientedTriangle 6 :=
  ([⟨1, 4, 2⟩, ⟨0, 2, 4⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩] : List (OrientedTriangle 6)).get face

/-- The twelve actual refined faces in their proposed compact original label bank. -/
private def refinedTriangles (face : Fin 12) : OrientedTriangle 12 :=
  ([⟨1, 6, 2⟩, ⟨0, 2, 6⟩, ⟨0, 6, 7⟩, ⟨0, 7, 3⟩, ⟨7, 6, 8⟩, ⟨7, 8, 9⟩,
      ⟨3, 7, 9⟩, ⟨8, 10, 9⟩, ⟨11, 9, 10⟩, ⟨3, 9, 4⟩, ⟨4, 9, 11⟩, ⟨4, 11, 5⟩] :
    List (OrientedTriangle 12)).get face

/-- Report the local and complementary values after the original whole-mesh equality is proved. -/
private def recordWhole {coarseEuler refinedEuler : Int} (_ : PLift (refinedEuler = coarseEuler))
    (localEuler exteriorEuler : Int) : IO Unit :=
  println (s!"The two complete sphere meshes have the same Euler count. The local patches count {localEuler} " ++
    s!"and their complements count {exteriorEuler} along 11 common directed polynomial intervals.")

/-- Check all four original sphere sides with exact retained source positions. -/
public def check {original : Prepared input equation} {refined : Prepared activeRefinedInput equation}
    {coarseProposal : MeshProposal original.flat.source} {refinedProposal : MeshProposal refined.flat.source}
    (coarse : SectionMesh coarseProposal) (fine : SectionMesh refinedProposal) : IO Unit := do
  let left ← site coarse (fun i : Fin 6 => ([61, 54, 47, 64, 67, 69] : List Nat).get i) (fun i => i.val < 3)
  let right ← site fine (fun i : Fin 10 => ([122, 120, 117, 98, 91, 126, 132, 137, 140, 143] : List Nat).get i)
    (fun i => i.val < 5)
  let coarseCycle ← accept (checkCycle coarse [7] left coarseNames)
  let refinedCycle ← accept (checkCycle fine [14, 15] right refinedNames)
  match Check.check Separated with
  | .invalid i _ => throw (IO.userError s!"Original polynomial brackets touch across common interval {i.val}.")
  | .valid _ =>
    let leftFaces := fun i : Fin 6 => (corner coarse (left i)).face.val
    let rightFaces := fun i : Fin 10 => (corner fine (right i)).face.val
    match Check.check (fun i : Fin 6 => leftFaces i = ([41, 39, 38, 38, 40, 41] : List Nat).get i) with
    | .invalid i _ => throw (IO.userError s!"Coarse original face {leftFaces i} changed at position {i.val}.")
    | .valid _ =>
      match Check.check (fun i : Fin 10 =>
        rightFaces i = ([89, 87, 81, 79, 78, 78, 82, 85, 86, 89] : List Nat).get i) with
      | .invalid i _ => throw (IO.userError s!"Refined original face {rightFaces i} changed at position {i.val}.")
      | .valid _ =>
        let old ← extract coarseCycle.down (fun i : Fin 6 => ([15, 21, 23, 26, 27, 28] : List Nat).get i)
          (fun i => 38 + i.val) coarseTriangles
        let finer ← extract refinedCycle.down
          (fun i : Fin 12 => ([27, 37, 39, 46, 47, 48, 49, 50, 51, 52, 53, 54] : List Nat).get i)
          (fun i => 78 + i.val) refinedTriangles
        let coarsePatch := old.saved.triangulation
        let refinedPatch := finer.saved.triangulation
        unless coarsePatch.internalEdges.length = 3 ∧ coarsePatch.boundary.length = 6 ∧
            refinedPatch.internalEdges.length = 13 ∧ refinedPatch.boundary.length = 10 do
          throw (IO.userError "The original matched local patch directed incidence counts changed.")
        let coarseSplit ← checkSplit old
        let refinedSplit ← checkSplit finer
        let coarseExterior := coarseSplit.exterior.accepted.triangulation
        let refinedExterior := refinedSplit.exterior.accepted.triangulation
        if patchEuler : refinedPatch.eulerCharacteristic = coarsePatch.eulerCharacteristic then
          if exteriorEuler : refinedExterior.eulerCharacteristic = coarseExterior.eulerCharacteristic then
            let proof : PLift (fine.owner.eulerCharacteristic = coarse.owner.eulerCharacteristic) :=
              ⟨coarseSplit.cut.euler_eq_of_replacement refinedSplit.cut patchEuler exteriorEuler⟩
            recordWhole proof coarsePatch.eulerCharacteristic coarseExterior.eulerCharacteristic
          else throw (IO.userError "The actual original complementary patch Euler comparison failed.")
        else throw (IO.userError "The actual original local patch Euler comparison failed.")

end TestPurelib.Geometry.ImplicitSphereExteriorCycle
