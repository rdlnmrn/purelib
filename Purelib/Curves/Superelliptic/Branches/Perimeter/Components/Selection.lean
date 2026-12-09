module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components
public import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Rat.Fraction

/-! # Read a signed fine source in its own retained first-return word -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- The original retained component position addressed by one signed fine source and incoming sheet. -/
abbrev SourcePosition (perimeter : attached.Perimeter) (source : Fin attached.2.1.positions.length)
    (sheet : Fin sheets) :=
  {position : perimeter.decomposition.Position //
    (perimeter.incoming.values source).forward (perimeter.decomposition.read position) = sheet}

/-- Read the exact retained component and orbit round for the actual fine source sheet.

The supplied source addresses a signed fine occurrence. Its original
incoming matching recovers the starting sheet, and the already prepared
complete decomposition lookup reads that sheet's original packet and round.
-/
def locateSource (perimeter : attached.Perimeter) (positions : perimeter.decomposition.Positions)
    (source : Fin attached.2.1.positions.length) (sheet : Fin sheets) : perimeter.SourcePosition source sheet :=
  let action := perimeter.incoming.values source
  let seed := action.backward sheet
  let position := positions.get seed
  let read := positions.read_get seed
  ⟨position, (congrArg action.forward read).trans (action.forward_backward sheet)⟩

/-- Reading the selected return recovers the seed of its original incoming sheet.

The fine incoming bijection and the location both use the same signed
source. Its injectivity identifies the original seed without a new lookup.
-/
theorem sourcePosition_seed (perimeter : attached.Perimeter) {source : Fin attached.2.1.positions.length}
    {sheet : Fin sheets} (seed : Fin sheets) (located : perimeter.SourcePosition source sheet)
    (incoming : (perimeter.incoming.values source).forward seed = sheet) :
    perimeter.decomposition.read located.val = seed :=
  (perimeter.incoming.values source).forward_injective (located.property.trans incoming.symm)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
