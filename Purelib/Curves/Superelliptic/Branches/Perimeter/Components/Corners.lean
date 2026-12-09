module

import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Meetings
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions.Indices
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices.OccurrenceImages
public import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Rat.Fraction

/-! # Meetings of the original fine outer component corner programs -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicSuccessor)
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
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Compare both actual signed endpoint images at consecutive positions on the original component word.

The bounded positions use the same retained orbit rounds and directed fine
sources. The cyclic successor includes the closing seam back to the first
word position. The endpoint samples keep their actual original incoming labels.
-/
def componentMeetingImages (perimeter : attached.Perimeter) (component : perimeter.Component)
    (firstRound lastRound : Fin component.2.labels.length) (firstSource lastSource : Fin attached.2.1.positions.length)
    (next : cyclicSuccessor (perimeter.componentWord_positive component)
      (perimeter.componentSourcePosition component firstRound firstSource) =
        perimeter.componentSourcePosition component lastRound lastSource)
    (firstCoordinates : Exteriors.Occurrence.Coordinates (attached.2.2.get firstSource))
    (lastCoordinates : Exteriors.Occurrence.Coordinates (attached.2.2.get lastSource))
    (firstSamples : Exteriors.Occurrence.Samples (attached.2.2.get firstSource) firstCoordinates
      ((perimeter.incoming.values firstSource).forward (component.2.get firstRound)) 1 (by constructor <;> decide))
    (lastSamples : Exteriors.Occurrence.Samples (attached.2.2.get lastSource) lastCoordinates
      ((perimeter.incoming.values lastSource).forward (component.2.get lastRound)) 0 (by constructor <;> decide)) :
    NamedEquivalent firstSamples.input.toApproximation.toNamed lastSamples.input.toApproximation.toNamed ×
      NamedEquivalent firstSamples.value.name lastSamples.value.name := by
  let first := attached.2.2.get firstSource
  let last := attached.2.2.get lastSource
  let firstSheet := (perimeter.incoming.values firstSource).forward (component.2.get firstRound)
  let lastSheet := (perimeter.incoming.values lastSource).forward (component.2.get lastRound)
  have meeting := perimeter.componentMeetingVertex component firstRound lastRound firstSource lastSource next
  exact fineRealized.identified.occurrenceMeetingImages (exteriors := fineRealized.sewn.1)
    (sewing := fineRealized.sewn.2) (vertices := fineRealized.vertices) first last
    firstCoordinates lastCoordinates firstSheet lastSheet firstSamples lastSamples meeting

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
