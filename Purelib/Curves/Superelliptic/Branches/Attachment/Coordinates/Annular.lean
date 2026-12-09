module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Realization
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation

/-! The original vertex labels and parameters of retained annular coordinate queries. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}

/-- Every actual saved annular fan uses its three original global labels and exact stored parameter triangle.

Retained ordinary vertices and polygon embeddedness are read internally
from the same fine package and saved G. The supplied query is the actual
original AnnularQuery value; no geometric matching certificate is added.
-/
theorem annular_fan_vertex_parameters
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length)
    : AnnularQuery.FanVertexParameters (saved.2.2.get hole).geometry (caps.get hole) := by
  let G := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let polygon := G.polygon
  have embedded : polygon.Embedded := by
    let property (separated : ParameterPath.Separation (saved.2.2.get hole).overlaps requested) : Prop :=
      ∀ candidate : ParameterPath.Polygon separated.path, candidate.Embedded
    have original : property G.separation := fun candidate => G.separation.embedded candidate
    exact (Eq.mp (congrArg property G.separation_eq) original) polygon
  exact AnnularQuery.fan_vertex_parameters G cap fine.2.property.1 embedded

/-- The unchanged actual saved annular row face keeps its three global labels and original second parameter triangle. -/
theorem annular_second_vertex_parameters
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length)
    : AnnularQuery.SecondVertexParameters (saved.2.2.get hole).geometry (caps.get hole) := by
  let G := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let polygon := G.polygon
  have embedded : polygon.Embedded := by
    let property (separated : ParameterPath.Separation (saved.2.2.get hole).overlaps requested) : Prop :=
      ∀ candidate : ParameterPath.Polygon separated.path, candidate.Embedded
    have original : property G.separation := fun candidate => G.separation.embedded candidate
    exact (Eq.mp (congrArg property G.separation_eq) original) polygon
  exact AnnularQuery.second_vertex_parameters G cap fine.2.property.1 embedded

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
