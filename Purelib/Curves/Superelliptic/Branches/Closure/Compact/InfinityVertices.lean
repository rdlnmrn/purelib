module

import Purelib.Curves.Superelliptic.Branches.Closure.Compact
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Polygon.Stokes.ActiveVertices
import Purelib.Topology.Surface.DiskClosure.Vertices
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic

/-! # Infinity centers of the original compact closure -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary.BoundaryCaps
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
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}
  {perimeter : attached.Perimeter}

/-- Read the active compact vertex at the center of the original return's disk.

The first face selects the center in the very same compact incidence
used for the closed Euler characteristic. Its ambient label and exact
incident faces are independent of this choice of local face.
-/
public def compactInfinityVertex (closed : perimeter.Closure)
    (component : Fin perimeter.decomposition.components.length) :
    Fin closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length :=
  DiskClosure.compactCenter closed (compactClosure closed).faces component
    (perimeter.componentWord_positive (perimeter.decomposition.components.get component))

/-- The compact infinity vertex expands to the original appended center of its disk. -/
public theorem compactInfinityVertex_original (closed : perimeter.Closure)
    (component : Fin perimeter.decomposition.components.length) :
    closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original
        (compactInfinityVertex closed component) =
      Fin.natAdd (fineRealized.vertices.count + caps.counts.total) component :=
  DiskClosure.compactCenter_original closed (compactClosure closed).faces
    closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original (compactClosure_face closed)
    component (perimeter.componentWord_positive (perimeter.decomposition.components.get component))

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
