module

import Purelib.Curves.Superelliptic.Branches.Collars.Images.Boundary.Native
public import Purelib.Curves.Superelliptic.Branches.Collars.Images
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Curves.Superelliptic.Branches.Collars
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-! The actual all-hole image function reads each saved cap's final inner
and native outer labels. The same retained separation proves embeddedness
internally, and the actual common-depth receipt supplies retained ordinary
vertices. No new label, image, cap or geometric evidence is prepared. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle (BranchOverlaps)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}

/-- The same saved final inner labels read their original retained inner images. -/
theorem images_inner
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length) :
    PreparedCapAt.InnerImages
      (path := (saved.2.2.get hole).geometry.retainedPath)
      (polygon := (saved.2.2.get hole).geometry.polygon)
      (collar := (saved.2.2.get hole).geometry.collar)
      (caps.get hole) (images fineRealized caps) :=
  PreparedCapAt.inner_images
    (path := (saved.2.2.get hole).geometry.retainedPath)
    (polygon := (saved.2.2.get hole).geometry.polygon)
    (collar := (saved.2.2.get hole).geometry.collar)
    (caps.get hole) (images fineRealized caps) (fun index => images_lift_inner fineRealized caps hole index)

/-- The original saved fan's actual outer side reads the same finer host in reversed order. -/
theorem images_fan
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length) :
    PreparedCapAt.FanImages
      (path := (saved.2.2.get hole).geometry.retainedPath)
      (polygon := (saved.2.2.get hole).geometry.polygon)
      (collar := (saved.2.2.get hole).geometry.collar)
      (caps.get hole) (images fineRealized caps) :=
  PreparedCapAt.fan_images
    (path := (saved.2.2.get hole).geometry.retainedPath)
    (polygon := (saved.2.2.get hole).geometry.polygon)
    (collar := (saved.2.2.get hole).geometry.collar)
    (caps.get hole) (images fineRealized caps) (images_native fineRealized caps hole)

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
