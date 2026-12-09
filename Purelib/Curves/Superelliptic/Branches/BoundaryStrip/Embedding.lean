module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Embedding.Inputs
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Embedding.ContactComparison
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Input
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Image
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Sample
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Fraction

/-!
# Contact comparisons of retained strip images

The saved input comparison determines contact and the fibre parameter
from agreement of the y images. Contact and equal fibres give comparisons
of both retained image channels using the original inverse caches.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Approximation.Rational
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

namespace StripCoordinate

/-- Operational agreement of the saved y images gives the original boundary contact and identical fibre parameter.

The proposition retains the exact original endpoint bank, both supplied
boundary preparations and both already saved strip coordinates. Their
complete image programs and input construction identities are preserved.
-/
@[expose] public def ImagesEmbedded
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (_bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (first last : Fin G.polygon.joinedReadings.length)
    {u v : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atU : Preparation G.polygon first u uUnit)
    (atV : Preparation G.polygon last v vUnit)
    (firstFibre lastFibre : Fraction.Rational)
    (_firstUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1)
    (_lastUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1)
    (firstRetained : StripCoordinate G atU firstFibre)
    (lastRetained : StripCoordinate G atV lastFibre)
    (_same : NamedEquivalent firstRetained.image.2.name lastRetained.image.2.name),
    Rational.Polygon.Boundary.Contact G.polygon.joinedReadings_pos first last u v ∧
      firstFibre = lastFibre

/-- The same saved y-image comparison determines the original indexed contact of the retained strip coordinates.

Each original parameter comparison transports its actual saved y program
to its exact original strip input. The input embedding theorem consumes
that same comparison chain; no coordinate, input, endpoint bank or image
is constructed again, and neither saved inverse cache is replaced.
-/
public theorem contact_of_y_equivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : ImagesEmbedded G := by
  intro bank first last u v uUnit vUnit atU atV firstFibre lastFibre firstUnit lastUnit
    firstRetained lastRetained same
  let inputs := firstRetained.parameter.symm.trans (same.trans lastRetained.parameter)
  exact stripInput_contact_of_equivalent G bank first last atU atV firstFibre lastFibre firstUnit lastUnit inputs

/-- Original indexed contact and equal unit fibres compare both saved chart-image channels.

The same input comparison consumes the two retained strip values and
construction identities. The original Progressive comparison preserves
both saved inverse caches; scalar image readbacks then recover the two
actual paired image owners. No strip input, coordinate, power cache or
paired image is prepared again.
-/
public def image_equivalent_of_contact
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    (bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (first last : Fin G.polygon.joinedReadings.length)
    {u v : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atU : Preparation G.polygon first u uUnit)
    (atV : Preparation G.polygon last v vUnit)
    (firstFibre lastFibre : Fraction.Rational)
    (firstFibreUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1) (lastFibreUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1)
    (firstRetained : StripCoordinate G atU firstFibre)
    (lastRetained : StripCoordinate G atV lastFibre)
    (contact : Boundary.Contact G.polygon.joinedReadings_pos first last u v)
    (fibres : firstFibre = lastFibre) :
    NamedEquivalent firstRetained.image.1.name lastRetained.image.1.name ×
      NamedEquivalent firstRetained.image.2.name lastRetained.image.2.name := by
  let inputNames := stripInput_equivalent_of_contact G bank first last atU atV firstFibre lastFibre
    firstFibreUnit lastFibreUnit firstRetained.input lastRetained.input
    firstRetained.input_eq lastRetained.input_eq contact fibres
  let inputs := GeometricApproximation.equivalent_of_named firstRetained.input lastRetained.input inputNames
  let inverse := Progressive.equivalent_of_inputs
    (neighborhoods := overlaps.cap.neighborhoods) (index := (faces.holes[hole.val]'hole.isLt).index)
    (input := firstRetained.input) (inside := fun stage => firstRetained.inside stage)
    (otherInput := lastRetained.input) (otherInside := fun stage => lastRetained.inside stage)
    firstRetained.coordinate lastRetained.coordinate inputs
  have firstImage : firstRetained.image.1.name = firstRetained.coordinate.value.name :=
    congrArg (fun image : CoherentNamed × CoherentNamed => image.1.name) firstRetained.image_eq
  have lastImage : lastRetained.image.1.name = lastRetained.coordinate.value.name :=
    congrArg (fun image : CoherentNamed × CoherentNamed => image.1.name) lastRetained.image_eq
  have firstParameter : firstRetained.image.2.name = firstRetained.input.toApproximation.toNamed :=
    congrArg (fun value : CoherentNamed => value.name) firstRetained.image_second
  have lastParameter : lastRetained.image.2.name = lastRetained.input.toApproximation.toNamed :=
    congrArg (fun value : CoherentNamed => value.name) lastRetained.image_second
  exact ⟨inverse.transport firstImage.symm lastImage.symm,
    inputNames.transport firstParameter.symm lastParameter.symm⟩

end StripCoordinate

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
