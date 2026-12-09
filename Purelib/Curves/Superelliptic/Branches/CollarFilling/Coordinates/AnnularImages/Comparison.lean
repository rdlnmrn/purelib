module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate
public import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Embedding
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-! Compare both saved image channels at the same retained parameters. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Geometry.Rational.Polygon.Collar
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

namespace AnnularQuery

/-- Equal saved scalar pairs compare both original strip-coordinate image channels. -/
private def images_of_parameters_eq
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {overlaps : BranchOverlaps cycle start}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    (bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (index : Fin G.polygon.joinedReadings.length)
    (firstParameters lastParameters : {pair : Fraction.Rational × Fraction.Rational //
      (0 ≤ pair.1 ∧ pair.1 ≤ 1) ∧ (0 ≤ pair.2 ∧ pair.2 ≤ 1)})
    (firstPrepared : BoundaryCurve.Preparation G.polygon index
      firstParameters.val.1 firstParameters.property.1)
    (lastPrepared : BoundaryCurve.Preparation G.polygon index
      lastParameters.val.1 lastParameters.property.1)
    (firstCoordinate : BoundaryCurve.Preparation.StripCoordinate G firstPrepared firstParameters.val.2)
    (lastCoordinate : BoundaryCurve.Preparation.StripCoordinate G lastPrepared lastParameters.val.2)
    (same : firstParameters.val = lastParameters.val) :
    NamedEquivalent firstCoordinate.image.1.name lastCoordinate.image.1.name ×
      NamedEquivalent firstCoordinate.image.2.name lastCoordinate.image.2.name :=
  BoundaryCurve.Preparation.StripCoordinate.image_equivalent_of_contact G bank index index
    firstPrepared lastPrepared firstParameters.val.2 lastParameters.val.2
    firstParameters.property.2 lastParameters.property.2 firstCoordinate lastCoordinate
    (.inl ⟨rfl, congrArg Prod.fst same⟩) (congrArg Prod.snd same)

/-- Both saved image channels over two original unit-parameter families.

Each query retains its actual bounded scalar pair, packet preparation
and strip realization. The family values determine only the original
parameter identities, with the same original row-index transport.
-/
@[expose] def ImagesAtParameters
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {overlaps : BranchOverlaps cycle start}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    (count : Nat) (count_eq : count = G.polygon.joinedReadings.length)
    (firstPairs lastPairs : (_index : Fin count) → (outer : Fraction.Rational) →
      (0 ≤ outer ∧ outer ≤ 1) → {pair : Fraction.Rational × Fraction.Rational //
      (0 ≤ pair.1 ∧ pair.1 ≤ 1) ∧ (0 ≤ pair.2 ∧ pair.2 ≤ 1)}) : Type 2 :=
  ∀ (index : Fin count) (outer : Fraction.Rational) (unit : 0 ≤ outer ∧ outer ≤ 1)
    (first : AtParameters G (Fin.cast count_eq index) (firstPairs index outer unit))
    (last : AtParameters G (Fin.cast count_eq index) (lastPairs index outer unit)),
    NamedEquivalent first.2.2.image.1.name last.2.2.image.1.name ×
      NamedEquivalent first.2.2.image.2.name last.2.2.image.2.name

/-- Compare the actual saved queries of two equal original unit-parameter families. -/
def images_at_parameters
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {overlaps : BranchOverlaps cycle start}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    (count : Nat) (count_eq : count = G.polygon.joinedReadings.length)
    (firstPairs lastPairs : (_index : Fin count) → (outer : Fraction.Rational) →
      (0 ≤ outer ∧ outer ≤ 1) → {pair : Fraction.Rational × Fraction.Rational //
      (0 ≤ pair.1 ∧ pair.1 ≤ 1) ∧ (0 ≤ pair.2 ∧ pair.2 ≤ 1)})
    (bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (samePairs : ∀ index outer unit,
      (firstPairs index outer unit).val = (lastPairs index outer unit).val) :
    ImagesAtParameters G count count_eq firstPairs lastPairs := by
  intro index outer unit first last
  have firstRead : first.1.val.val = (firstPairs index outer unit).val :=
    congrArg Subtype.val first.1.property
  have lastRead : last.1.val.val = (lastPairs index outer unit).val :=
    congrArg Subtype.val last.1.property
  have same : first.1.val.val = last.1.val.val :=
    firstRead.trans ((samePairs index outer unit).trans lastRead.symm)
  exact images_of_parameters_eq G bank (Fin.cast count_eq index)
    first.1.val last.1.val first.2.1 last.2.1 first.2.2 last.2.2 same

end AnnularQuery

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
