module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FaceQueries.Annular
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularReadings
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

/-- Dispatch one original indexed payload to its retained paired image. -/
@[expose] def image_at {α β : Type u} {Left : α → Type v} {Right : β → Type v}
    (leftImage : (index : α) → Left index → CoherentNamed × CoherentNamed)
    (rightImage : (index : β) → Right index → CoherentNamed × CoherentNamed) :
    (position : Sum α β) → Sum.elim Left Right position → CoherentNamed × CoherentNamed :=
  Sum.rec (α := α) (β := β)
    (motive := fun position => Sum.elim Left Right position → CoherentNamed × CoherentNamed)
    leftImage rightImage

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
  {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
  {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

/-- Read the paired image of the same saved annular or inner point query. -/
@[expose] def image
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {position : PreparedCapAt.FacePosition cap} {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt G cap position outer inner outerUnit innerUnit) : CoherentNamed × CoherentNamed :=
  image_at
    (α := Fin.Family.Coordinate G.collar.count (fun _ => cap.interior + 2))
    (β := Fin (G.collar.count - 3 + 1))
    (Left := fun position => AnnularQuery G cap position outer inner outerUnit innerUnit)
    (Right := fun face => ULift.{2} (InnerQuery G cap face outer inner))
    (fun (_position : Fin.Family.Coordinate G.collar.count (fun _ => cap.interior + 2)) actual =>
      AnnularQuery.image G cap actual)
    (fun (_face : Fin (G.collar.count - 3 + 1)) actual => actual.down.2.image)
    position query

/-- Closed statement that a saved annular query gives the same paired image through the indexed reader. -/
@[expose] def AnnularImageEqStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {position : Fin.Family.Coordinate G.collar.count (fun _ => cap.interior + 2)}
    {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : AnnularQuery G cap position outer inner outerUnit innerUnit),
    image G cap (position := .inl position) query = AnnularQuery.image G cap query

/-- A saved annular query gives the same paired image through the indexed reader. -/
theorem annular_image_eq : AnnularImageEqStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified
    _blockCount _blockSizes _blockTotal _blockTotal_eq _block _G _blockSize_eq _cap _position _outer _inner
    _outerUnit _innerUnit _query
  rfl

end QueryAt

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end

-- The original equation dispatch reduces its exact paired image reader at known tags.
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

namespace FaceQuery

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
  {requested : Fraction.Rational}

/-- Read the paired image of the same saved cap-face occurrence without decoding again. -/
def image
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {index : Fin cap.triangles.length} {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : FaceQuery G cap index outer inner outerUnit innerUnit) : CoherentNamed × CoherentNamed :=
  QueryAt.image G cap query.2

/-- Read the original named curve comparison of that same saved cap-face image. -/
def image_equation
    {overlaps : BranchOverlaps cycle start}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {index : Fin cap.triangles.length} {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : FaceQuery G cap index outer inner outerUnit innerUnit) :
    NamedEquivalent (Name.Coherent.Power.positivePower (image G cap query).2
      (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (image G cap query).1).name :=
  QueryAt.image_equation G cap query.2

/-- Scalar equality of the saved face index preserves its actual paired image. -/
theorem image_cast
    {overlaps : BranchOverlaps cycle start}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {first last : Fin cap.triangles.length} {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (same : first = last)
    (query : FaceQuery G cap first outer inner outerUnit innerUnit) :
    image G cap (Eq.mp (congrArg
      (fun index => FaceQuery G cap index outer inner outerUnit innerUnit) same) query) = image G cap query := by
  cases same
  rfl

/-- The uniform saved image is unchanged by the original annular occurrence view. -/
theorem annular_image
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (face : Fin (cap.interior + 2))
    (outer inner : Fraction.Rational) (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (query : FaceQuery G cap (cap.annularIndex index face) outer inner outerUnit innerUnit) :
    image G cap query = AnnularQuery.image G cap
      (annular G cap index face outer inner outerUnit innerUnit query) := by
  let saved := annular G cap index face outer inner outerUnit innerUnit query
  exact ((annular_readback G cap index face outer inner outerUnit innerUnit
    (fun _position actual => QueryAt.image G cap actual) query).symm).trans
      (QueryAt.annular_image_eq G cap saved)

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
