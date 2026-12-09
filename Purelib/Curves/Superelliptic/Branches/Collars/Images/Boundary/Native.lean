module

public import Purelib.Curves.Superelliptic.Branches.Collars.Images
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Curves.Superelliptic.Branches.Collars
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-!
# The original native endpoints of the cap images

The retained separation certifies the actual saved path. Both native labels
then read the original programs of the finer ordinary vertex bank.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle (BranchOverlaps)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

section SavedPath

variable {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : Exteriors refined} {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole} {continuations : boundary.Continuations identified}
  {lifted : continuations.Lift} {base : Fin sheets} {cycle : lifted.Cycle base}
  {start : Nat} {overlaps : BranchOverlaps cycle start} {requested : Fraction.Rational}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Separation

/-- Read embeddedness at an actual saved path using only its original separation identity. -/
private theorem embedded_at_path
    (seed : SamplingPreparation overlaps requested)
    (directions : seed.sampling.DirectionPreparation)
    (retained : {path : ParameterPath overlaps seed.budget // path = directions.refineSeams.path})
    (saved : Separation overlaps requested)
    (saved_eq : saved = ofDirections overlaps seed directions retained)
    (polygon : Polygon retained.val) : polygon.Embedded := by
  let property (actual : Separation overlaps requested) : Prop :=
    ∀ candidate : Polygon actual.path, candidate.Embedded
  have original : property saved := fun candidate => saved.embedded candidate
  exact (Eq.mp (congrArg property saved_eq) original) polygon

end ParameterPath.Separation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end SavedPath

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}

/-- Both saved native endpoints read the same actual finer host's original programs.

The same original separation supplies embeddedness at its retained path.
The actual fine refinement supplies its saved-vertex identity, and the
existing global image law supplies both shared readings internally.
-/
theorem images_native
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length) :
    PreparedCapAt.NativeImages
      (path := (saved.2.2.get hole).geometry.retainedPath)
      (polygon := (saved.2.2.get hole).geometry.polygon)
      (collar := (saved.2.2.get hole).geometry.collar)
      (caps.get hole) (images fineRealized caps) := by
  let row := saved.2.2.get hole
  let G := row.geometry
  have embedded := ParameterPath.Separation.embedded_at_path
    G.samplingPreparation G.localPreparation.balanced.2.2.val G.localPreparation.retained
    G.separation G.separation_eq G.polygon
  exact PreparedCapAt.native_images
    (path := G.retainedPath) (polygon := G.polygon)
    (collar := G.collar) (caps.get hole) (images fineRealized caps)
    fine.2.property.1 embedded (fun index => images_lift_shared fineRealized caps hole index)

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
