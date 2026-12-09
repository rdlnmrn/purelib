module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Winding
public import Purelib.Curves.Superelliptic.Ramification
import Purelib.Data.Fin.Bijection.Decomposition.Complete
import Purelib.Data.Nat.Coprime.Basic
import Purelib.Data.Rat.Fraction

/-! # Component count of the retained fine perimeter -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Nat.Coprime.Basic (CoprimeCertificate)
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

/-- The retained fine perimeter has exactly one component when the original degrees are coprime.

The saved fine return acts on the original sheets of this attachment.
Its winding makes it a single cycle, so its stored complete decomposition
contains exactly one packet and hence one closed signed residual word.
-/
public theorem components_length_of_coprime [Curve.Bounds curve] (perimeter : attached.Perimeter)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree) :
    perimeter.decomposition.components.length = 1 :=
  perimeter.decomposition.components_length_singleCycle neighborhoods.sheetsPositive
    (FrameSources.Prefixes.singleCycle_of_coprime (framed := domains.val)
      (table := perimeter.prefixes) coprime)

/-- The original coprime fine return has one component, equal to the original ramification divisor. -/
public theorem components_length_eq_ramification_of_coprime [Curve.Bounds curve] (perimeter : attached.Perimeter)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree) :
    perimeter.decomposition.components.length = curve.ramificationDivisor :=
  (components_length_of_coprime perimeter coprime).trans
    (coprime.eq_one_of_dvd curve.ramificationDivisor_dvd_sheets curve.ramificationDivisor_dvd_degree).symm

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
