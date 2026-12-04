module

public import Purelib.Geometry.Surfaces.Implicit.Mesh
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Ambient
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Excision.Physical
import Purelib.Data.Fin.Check

/-! # Exact physical section replacement across an original coordinate plane -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionMesh

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation.RegionProposal

section Sides

variable {ambientCount faceCount : Nat} {values : Fin ambientCount → Rational}
  {source : Fin faceCount → Fin 3 → EdgeRoot values} {proposal : MeshProposal source}
  (mesh : SectionMesh proposal) (position : Fin proposal.vertexCount → Vector3 Rational)
  (axis : Fin 3) (level : Rational)

/-- The indexed face corner reads the specified coordinate of its actual retained physical vertex. -/
@[expose] public def cornerCoordinate (face : Fin faceCount) (slot : Fin 3) : Rational :=
  spatialCoordinate (position (⟨face, slot⟩ : Corner mesh.owner).vertex) axis

/-- All original corners of this selected face lie on the closed lower side of the displayed plane. -/
@[expose] public def BelowPlane (face : Fin faceCount) : Prop :=
  ∀ slot : Fin 3, mesh.cornerCoordinate position axis face slot ≤ level

/-- The lower-side test checks exactly the three original displayed corners. -/
public instance (face : Fin faceCount) : Decidable (mesh.BelowPlane position axis level face) := by
  unfold BelowPlane
  exact @Nat.decidableForallFin _ _ (fun _ => inferInstance)

/-- A whole original triangular face lies on one of the two closed sides of the displayed plane. -/
@[expose] public def RespectsPlane (face : Fin faceCount) : Prop :=
  mesh.BelowPlane position axis level face ∨
    ∀ slot : Fin 3, level ≤ mesh.cornerCoordinate position axis face slot

/-- Check both closed-side alternatives through the actual original corners. -/
public instance (face : Fin faceCount) : Decidable (mesh.RespectsPlane position axis level face) := by
  unfold RespectsPlane
  letI : Decidable (∀ slot : Fin 3, level ≤ mesh.cornerCoordinate position axis face slot) :=
    @Nat.decidableForallFin _ _ (fun _ => inferInstance)
  infer_instance

set_option genInjectivity false in
/-- The selected physical lower cap has a checked axis separation and actual directed excision. -/
public structure AxisExcision where
  /-- No original face crosses the displayed coordinate plane. -/
  sides : ∀ face, mesh.RespectsPlane position axis level face
  /-- The lower cap and original exterior retain their exact directed seam. -/
  cut : Selection.SelectedExcision mesh.manifold.incidence (mesh.BelowPlane position axis level)

end Sides

variable {firstAmbient lastAmbient firstCount lastCount : Nat}
  {firstValues : Fin firstAmbient → Rational} {lastValues : Fin lastAmbient → Rational}
  {firstSource : Fin firstCount → Fin 3 → EdgeRoot firstValues}
  {lastSource : Fin lastCount → Fin 3 → EdgeRoot lastValues}
  {firstProposal : MeshProposal firstSource} {lastProposal : MeshProposal lastSource}
  (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
  (firstPosition : Fin firstProposal.vertexCount → Vector3 Rational)
  (lastPosition : Fin lastProposal.vertexCount → Vector3 Rational)
  (axis : Fin 3) (level : Rational)

set_option genInjectivity false in
/-- The displayed plane admits two actual excisions and their exact geometric comparison, or a typed failure. -/
public inductive AxisReplacement
  /-- The actual original first triangle has corners strictly on both sides. -/
  | firstStraddles (face : Fin firstCount) (failure : ¬ first.RespectsPlane firstPosition axis level face)
  /-- The actual original last triangle has corners strictly on both sides. -/
  | lastStraddles (face : Fin lastCount) (failure : ¬ last.RespectsPlane lastPosition axis level face)
  /-- The original first lower cap or its exterior failed the actual excision checker. -/
  | firstExcision
      (attempt : Selection.ExcisionPreparation first.manifold.incidence (first.BelowPlane firstPosition axis level))
      (failure : attempt.certified = none)
  /-- The original last lower cap or its exterior failed after the first cut was accepted. -/
  | lastExcision (initial : first.AxisExcision firstPosition axis level)
      (attempt : Selection.ExcisionPreparation last.manifold.incidence (last.BelowPlane lastPosition axis level))
      (failure : attempt.certified = none)
  /-- The two exact axis cuts are retained with their attempted geometric replacement. -/
  | compared (initial : first.AxisExcision firstPosition axis level)
      (final : last.AxisExcision lastPosition axis level)
      (result : Selection.PhysicalComparison initial.cut final.cut firstPosition lastPosition)

/-- Check both actual cuts and compare their original directed seam, complement and regional Euler counts. -/
public def checkAxisReplacement : AxisReplacement first last firstPosition lastPosition axis level := by
  match Check.check (first.RespectsPlane firstPosition axis level) with
  | .invalid face failure => exact .firstStraddles face failure
  | .valid firstSides =>
    match Check.check (last.RespectsPlane lastPosition axis level) with
    | .invalid face failure => exact .lastStraddles face failure
    | .valid lastSides =>
      let firstAttempt := Selection.prepareExcision first.manifold.incidence first.closed
        (first.BelowPlane firstPosition axis level)
      match firstResult : firstAttempt.certified with
      | none => exact .firstExcision firstAttempt firstResult
      | some firstCut =>
        let initial : first.AxisExcision firstPosition axis level := ⟨firstSides, firstCut⟩
        let lastAttempt := Selection.prepareExcision last.manifold.incidence last.closed
          (last.BelowPlane lastPosition axis level)
        match lastResult : lastAttempt.certified with
        | none => exact .lastExcision initial lastAttempt lastResult
        | some lastCut =>
          exact .compared initial ⟨lastSides, lastCut⟩
            (Selection.comparePhysical firstCut lastCut firstPosition lastPosition)

end Purelib.Geometry.Surfaces.Implicit.SectionMesh
