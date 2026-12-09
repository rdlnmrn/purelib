module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.ImagesQueryAt.Readback
-- The original equation dispatch reduces its exact paired image reader at known tags.
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.ImagesQueryAt.Readback
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-! Saved cap-face images retain the original annular StripCoordinate or
inner Cap.Point. Their complete curve comparisons consume those same
original image programs and original coordinate caches. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace QueryAt

universe u v w

/-- Produce a property of the actual supplied image reader at its original indexed payload.

Both branch laws concern that same reader at a known tag. The complete
function therefore returns the property of that reader without comparing
it to a second independently instantiated dispatch function.
-/
private def image_at_property {α β : Type u} {Left : α → Type v} {Right : β → Type v}
    (read : (position : Sum α β) → Sum.elim Left Right position → CoherentNamed × CoherentNamed)
    (property : CoherentNamed × CoherentNamed → Sort w)
    (leftProperty : (index : α) → (actual : Left index) → property (read (.inl index) actual))
    (rightProperty : (index : β) → (actual : Right index) → property (read (.inr index) actual)) :
    (position : Sum α β) → (actual : Sum.elim Left Right position) →
      property (read position actual) :=
  Sum.rec (α := α) (β := β)
    (motive := fun position => (actual : Sum.elim Left Right position) → property (read position actual))
    leftProperty rightProperty

/-- Retarget the original curve comparison through an equality of its actual saved image pair. -/
private def equation_of_image_eq (sheets : Nat) (polynomial : CoefficientPolynomial)
    (original saved : CoherentNamed × CoherentNamed) (same : saved = original)
    (equation : NamedEquivalent
      (Name.Coherent.Power.positivePower original.2 (sheets - 1)).name
      (Horner.polynomialEval polynomial original.1).name) :
    NamedEquivalent (Name.Coherent.Power.positivePower saved.2 (sheets - 1)).name
      (Horner.polynomialEval polynomial saved.1).name :=
  equation.transport
    (congrArg (fun pair : CoherentNamed × CoherentNamed =>
      (Name.Coherent.Power.positivePower pair.2 (sheets - 1)).name) same.symm)
    (congrArg (fun pair : CoherentNamed × CoherentNamed =>
      (Horner.polynomialEval polynomial pair.1).name) same.symm)

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
  {requested : Fraction.Rational} {overlaps : BranchOverlaps cycle start}
  {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
  {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

/-- The exact complete operational curve-comparison function for the same saved cap query.

This exposed function type retains every original implicit position, clock
and unit bound and the original query value. Its result is comparison data,
with the same two saved image channels and independent finite requests.
-/
@[expose] def ImageEquation
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    : Type 2 :=
  ∀ {position : PreparedCapAt.FacePosition cap} {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt G cap position outer inner outerUnit innerUnit),
    NamedEquivalent (Name.Coherent.Power.positivePower (image G cap query).2
      (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (image G cap query).1).name

/-- The same saved cap-face channels satisfy the original superelliptic equation.

The annular branch transports its original Progressive equation through
its saved image identity. The inner branch reads the equation already
stored in that same Cap.Point; neither branch prepares another point.
-/
def image_equation
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) : ImageEquation G cap := by
  intro position outer inner outerUnit innerUnit query
  exact image_at_property
    (α := Fin.Family.Coordinate G.collar.count (fun _ => cap.interior + 2))
    (β := Fin (G.collar.count - 3 + 1))
    (Left := fun position => AnnularQuery G cap position outer inner outerUnit innerUnit)
    (Right := fun face => ULift.{2} (InnerQuery G cap face outer inner))
    (fun (position : PreparedCapAt.FacePosition cap)
      (actual : QueryAt G cap position outer inner outerUnit innerUnit) =>
      image G cap (position := position) (outer := outer) (inner := inner)
        (outerUnit := outerUnit) (innerUnit := innerUnit) actual)
    (fun pair => NamedEquivalent
      (Name.Coherent.Power.positivePower pair.2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial pair.1).name)
    (fun (_position : Fin.Family.Coordinate G.collar.count (fun _ => cap.interior + 2)) actual =>
      equation_of_image_eq sheets curve.polynomial actual.2.2.coordinate.image actual.2.2.image
        actual.2.2.image_eq actual.2.2.coordinate.image_equation)
    (fun (_face : Fin (G.collar.count - 3 + 1)) actual => actual.down.2.equation)
    position query

end QueryAt

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
