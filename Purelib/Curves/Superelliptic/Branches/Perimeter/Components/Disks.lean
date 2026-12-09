module

import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Fan
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk
import Purelib.Data.Rat.Fraction

/-! # Indexed disks on the original infinity return components -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary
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

/-- Read one exact component word at its retained decomposition index. -/
@[expose] public def componentWordAt (perimeter : attached.Perimeter)
    (component : Fin perimeter.decomposition.components.length) :
    List (OrientedEdge (fineRealized.vertices.count + caps.counts.total)) :=
  perimeter.componentWord (perimeter.decomposition.components.get component)

/-- One supplied original return's opposite fan in the common attachment vertex bank. -/
public abbrev ComponentDisk (perimeter : attached.Perimeter)
    (component : Fin perimeter.decomposition.components.length) : Type :=
  BoundaryCaps.Disk component (perimeter.componentWordAt component)

/-- Reverse the actual local fan and embed its original faces and own center once. -/
public def prepareComponentDisk (perimeter : attached.Perimeter)
    (component : Fin perimeter.decomposition.components.length) : perimeter.ComponentDisk component :=
  let packet := perimeter.decomposition.components.get component
  BoundaryCaps.Disk.ofFan component (perimeter.componentWordAt component) (perimeter.componentFan packet)
    (perimeter.componentFan_boundary packet) (perimeter.componentFan_face packet)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
