module

import Purelib.Curves.Superelliptic.Branches.Closure.Euler
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.DiskClosure.Active
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic

/-! # Compact Euler count of the exact closed infinity disk incidence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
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

/-- The exact compact closed incidence gains one per original retained infinity disk.

The original capped mesh contributes its actual active labels. The
same disk family preserves them and adds exactly one used center per
component, and the compact triangulations retain their original edge
and face counts at either supplied anchor.
-/
public theorem closure_compact_eulerCharacteristic_eq {perimeter : attached.Perimeter}
    (closed : perimeter.Closure) : BoundaryCaps.DiskClosure.CompactEuler closed :=
  BoundaryCaps.DiskClosure.compact_euler_eq closed perimeter.componentWordAt_reordering
    (fun index => perimeter.componentWord_positive (perimeter.decomposition.components.get index))
    (closure_eulerCharacteristic_eq closed)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
