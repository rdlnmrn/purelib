module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FaceQueries
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Approximation.Gaussian.Name.Coherent

/-! Read the original chart inputs of the two decoded cap face kinds. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable
    {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- The displayed rational of a retained coherent parameter name. -/
private def displayedParameter (parameter : CoherentNamed) : Canonical :=
  (parameter.name.process.ball parameter.name.state).center

namespace QueryAt

/-- Read the original chart parameter of the actual saved face at the supplied sample stage.

Annular faces reuse the retained strip input. Inner faces read the exact
parameter of the original stored cap point, constant at every stage.
-/
public def chartParameter
    {position : PreparedCapAt.FacePosition cap}
    (query : QueryAt G cap position outer inner outerUnit innerUnit) (stage : Nat) :
    Canonical := by
  cases position with
  | inl index =>
    change AnnularQuery G cap index outer inner outerUnit innerUnit at query
    exact query.2.2.input.sample stage
  | inr face =>
    change ULift.{2} (InnerQuery G cap face outer inner) at query
    exact displayedParameter query.down.2.image.2

/-- Closed statement that an annular face reads the original saved strip sample at the same stage. -/
@[expose] public def ChartParameterAnnularStatement : Prop :=
  ∀ {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (position : Fin.Family.Coordinate G.collar.count (fun _ => cap.interior + 2))
    (query : AnnularQuery G cap position outer inner outerUnit innerUnit) (stage : Nat),
    chartParameter G cap (position := .inl position)
        (outer := outer) (inner := inner) (outerUnit := outerUnit) (innerUnit := innerUnit) query stage =
      query.2.2.input.sample stage

set_option cleanup.letToHave false in
/-- An annular face reads the original saved strip sample at the same stage. -/
public theorem chartParameter_annular : ChartParameterAnnularStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells
    _refined _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base
    _common _fine _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps
    _fineIdentified _blockCount _blockSizes _blockTotal _blockTotal_eq _block _G _blockSize_eq _cap
    _outer _inner _outerUnit _innerUnit _position _query _stage
  unfold chartParameter
  rfl

/-- Closed statement that an inner query reads its exact original face parameter at every observation stage. -/
@[expose] public def ChartParameterInnerStatement : Prop :=
  ∀ {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (face : Fin (G.collar.count - 3 + 1))
    (query : InnerQuery G cap face outer inner) (stage : Nat),
    chartParameter G cap (position := .inr face)
        (outer := outer) (inner := inner) (outerUnit := outerUnit) (innerUnit := innerUnit)
        (ULift.up query) stage =
      InnerFilling.facePoint G.polygon G.collar
        cap.subdivisionTail.fillingTail.inner.2 face outer inner

set_option cleanup.letToHave false in
/-- An inner query reads its exact original face parameter at every observation stage. -/
public theorem chartParameter_inner : ChartParameterInnerStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells
    _refined _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base
    _common _fine _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps
    _fineIdentified _blockCount _blockSizes _blockTotal _blockTotal_eq _block _G _blockSize_eq _cap
    _outer _inner _outerUnit _innerUnit _face query _stage
  unfold chartParameter
  exact (congrArg displayedParameter query.2.parameter_eq).trans (rfl)

end QueryAt

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
