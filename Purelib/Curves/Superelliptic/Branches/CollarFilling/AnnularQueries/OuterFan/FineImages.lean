module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularReadings
import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Images
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Refinement.Clocks
import Purelib.Data.Fin.Product.Code
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates

/-! # Read the original outer fan image in its retained fine side names -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

set_option cleanup.letToHave false in
/-- Compare the supplied native cap's actual paired names with its signed fine host samples. -/
@[expose] public def OuterFanFineImages : Type 3 :=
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
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (initial : CoherentNamed × CoherentNamed)
    (query : OuterFanPoint G cap index fan time unit zeroUnit)
    (_read : initial = query.2.2.image)
    (_retains : CellMeshes.Refinement.Retains refined fine),
    let polygon := G.polygon
    let collar := G.collar
    let subdivision := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      subdivision.indexed.val subdivision.indexed.property (Code.encode index fan.rev)
    let spatial := subdivision.spatial
    let words := subdivision.words
    ∀ (fineCoordinates : entry.FineCoordinates spatial words)
      (fineRetained : entry.FineSamples spatial words fineCoordinates (1 - time)
        (EdgeBank.Entry.orientedTime_inside true unit)),
    NamedEquivalent initial.1.name
      (Named.exact (entry.hostPoint fine spatial words (1 - time))) ×
    NamedEquivalent initial.2.name
      (entry.fineValue fine spatial words fineCoordinates (1 - time)
        (EdgeBank.Entry.orientedTime_inside true unit) fineRetained).name

/-- Relabel both comparisons through the exact paired image readback. -/
private def transportFineImages (initial actual : CoherentNamed × CoherentNamed)
    (fineBase fineRoot : Named) (read : initial = actual)
    (compared : NamedEquivalent actual.1.name fineBase × NamedEquivalent actual.2.name fineRoot) :
    NamedEquivalent initial.1.name fineBase × NamedEquivalent initial.2.name fineRoot :=
  let readBase (images : CoherentNamed × CoherentNamed) := images.1.name
  let readRoot (images : CoherentNamed × CoherentNamed) := images.2.name
  ⟨compared.1.transport (congrArg readBase read).symm (Eq.refl fineBase),
    compared.2.transport (congrArg readRoot read).symm (Eq.refl fineRoot)⟩

set_option cleanup.letToHave false in
/-- Read the original native outer cap image through its existing fine side comparison. -/
public def compareOuterFanFineImages : OuterFanFineImages := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes
    blockTotal blockTotal_eq block G blockSize_eq cap index fan time unit zero initial query imageRead retains
    polygon collar subdivision entry spatial words coordinates samples
  let capNames : CoherentNamed × CoherentNamed := query.2.2.image
  let fineBase : Named := Named.exact (entry.hostPoint fine spatial words (1 - time))
  let fineRoot : Named := (entry.fineValue fine spatial words coordinates (1 - time)
    (EdgeBank.Entry.orientedTime_inside true unit) samples).name
  let compared : NamedEquivalent capNames.1.name fineBase × NamedEquivalent capNames.2.name fineRoot :=
    @fan_outer_images sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells
      refined exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
      fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes
      blockTotal blockTotal_eq block G blockSize_eq cap index fan time unit zero query retains coordinates samples
  exact transportFineImages initial capNames fineBase fineRoot imageRead compared

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
