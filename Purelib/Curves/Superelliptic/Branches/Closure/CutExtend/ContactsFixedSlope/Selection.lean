module

public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Selection
import Purelib.Curves.Superelliptic.Branches.Collars.Paid.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.Collars.Paid

/-! # Select the original fixed-slope cap observation from a retained closed contact bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open SewnPrimitiveContacts (ContactBank)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {slope reserve : Fin curve.polynomial.natDegree → Rational}
  {saved : EnergyCollars realized frame.paidAt start requested slope reserve} {fine : saved.val.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved.val fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- Select one cap observation stage from the original retained closed contact bank.

Each cap uses the fixed support of its own paid physical collar. The
closed bank provides the common tolerance before any cap corners are
observed. The result keeps the actual sampled rows and their row proof.
-/
public def prepareClosedCutFixedSlopeSelection
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    {indices : List (Fin closed.2.val.attachment.triangles.length)}
    {boundary : List
      (OrientedEdge (fineRealized.vertices.count + caps.counts.total + perimeter.decomposition.components.length))}
    {patch : CutPatch closed.2.val.attachment.indexed.triangulation.faces indices boundary}
    {assembly : CutPatch.Assembly closed.2.val.attachment.indexed.triangulation.faces patch}
    (bank : ContactBank assembly)
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    (depth firstStart lastStart floor : Nat) (target : Rational) (positive : 0 < target) :
    FixedSlopeContactSelection (frame := frame) caps rows depth (bank.perContactAllowance target) := by
  have radii : FixedSlopeSupportRadii frame saved.val := fixedSlope_radius_bound saved
  exact prepareFixedSlopeContactTables (frame := frame) caps radii rows depth firstStart lastStart floor
    (bank.perContactAllowance target) (bank.perContactAllowance_positive positive)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
