module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Image
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Readings
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Sample
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Curves.Superelliptic.Charts.Branch.Map
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Affine
import Purelib.Curves.Superelliptic.Charts.Branch.Cap

/-!
# Original outer endpoint comparison on the curved strip

At each endpoint the original retained inverse and paired image
compare with their supplied endpoint caches using the same sampled input.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

open Purelib.Polynomial.Approximation.Gaussian

namespace StripCoordinate

variable {G : Collar.SeparatedBalancedPreparation cycle overlaps requested}
  {index : Fin G.polygon.joinedReadings.length}
  {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {prepared : Preparation G.polygon index time unit} {fibreTime : Fraction.Rational}

/-- The inner endpoint input is operationally equivalent to the original exact inner point stream. -/
public def zero_inputs (retained : StripCoordinate G prepared 0) :
    Equivalent retained.input.toApproximation
      (GeometricApproximation.exact
        (Collar.innerPoint G.polygon G.collar index time)).toApproximation :=
  Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (fun stage =>
    (GeometricApproximation.toApproximation_sample retained.input stage).trans
      (((retained.sample stage).trans (Affine.line_zero _ _)).trans
        ((GeometricApproximation.exact_sample _ stage).symm.trans
          (GeometricApproximation.toApproximation_sample _ stage).symm)))

/-- The inner endpoint image agrees operationally with an actual retained coordinate of the same original inner point.

The exact-point inverse cache is supplied as data. Its original
Progressive embedding retains that cache, and the input comparison uses
only the owned zero-fibre sample law. Neither independently prepared
inverse output is replaced by the other's literal finite samples.
-/
public def zero_image (retained : StripCoordinate G prepared 0)
    {pointInside : (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
      (Collar.innerPoint G.polygon G.collar index time)}
    (point : Coordinate overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
      (Collar.innerPoint G.polygon G.collar index time) pointInside) :
    NamedEquivalent retained.image.1.name point.image.1.name ×
      NamedEquivalent retained.image.2.name point.image.2.name := by
  let inner := Collar.innerPoint G.polygon G.collar index time
  let equivalent := retained.zero_inputs
  let original := Progressive.ofCoordinate point
  let first := (Progressive.equivalent_of_inputs retained.coordinate original equivalent).trans
    (Progressive.ofCoordinate_equivalent point)
  have firstName : retained.image.1.name = retained.coordinate.value.name :=
    congrArg (fun value : CoherentNamed × CoherentNamed => value.1.name) retained.image_eq
  have firstParameter : retained.image.2.name = retained.input.toApproximation.toNamed :=
    congrArg (fun value : CoherentNamed => value.name) retained.image_second
  have lastParameter : point.image.2.name = (CoherentNamed.Coherence.exact inner).name :=
    congrArg (fun value : CoherentNamed => value.name) point.image_second
  let second := (Sequence.Name.Equivalence.approximationEquivalent_toNamed equivalent).trans
    (Evaluation.Geometric.exact_equivalent inner).symm
  exact ⟨first.transport firstName.symm rfl, second.transport firstParameter.symm lastParameter.symm⟩

end StripCoordinate

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

open Purelib.Polynomial.Approximation.Gaussian

namespace StripCoordinate

variable {G : Collar.SeparatedBalancedPreparation cycle overlaps requested}
  {index : Fin G.polygon.joinedReadings.length}
  {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {prepared : Preparation G.polygon index time unit} {fibreTime : Fraction.Rational}

/-- The outer endpoint input is operationally equivalent to the exact original supplied boundary input.

Only the owned scalar sample law at fibre parameter one is used. It
compares the original geometric approximation owners with their original
bookkeeping; it does not identify separately named cap-image samples.
-/
public def one_inputs (retained : StripCoordinate G prepared 1) :
    Equivalent retained.input.toApproximation
      (prepared.readings.overlap (row G.polygon index)).input.toApproximation :=
  Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (fun stage =>
    (GeometricApproximation.toApproximation_sample retained.input stage).trans
      (((retained.sample stage).trans (Affine.line_one _ _)).trans
        (GeometricApproximation.toApproximation_sample _ stage).symm))

set_option cleanup.letToHave false in
/-- Both outer endpoint image programs agree operationally with the same supplied original boundary coordinate.

The two complete inverse caches remain distinct actual values. The
original Progressive comparison consumes their actual input comparison;
the y-channel comparison preserves both original named programs.
-/
public def one_image (retained : StripCoordinate G prepared 1) :
    NamedEquivalent retained.image.1.name prepared.coordinate.image.1.name ×
      NamedEquivalent retained.image.2.name prepared.coordinate.image.2.name := by
  let equivalent := retained.one_inputs
  let first := Progressive.equivalent_of_inputs retained.coordinate prepared.coordinate equivalent
  have firstName : retained.image.1.name = retained.coordinate.value.name :=
    congrArg (fun value : CoherentNamed × CoherentNamed => value.1.name) retained.image_eq
  have firstParameter : retained.image.2.name = retained.input.toApproximation.toNamed :=
    congrArg (fun value : CoherentNamed => value.name) retained.image_second
  have lastParameter : prepared.coordinate.image.2.name =
      (prepared.readings.overlap (row G.polygon index)).input.toApproximation.toNamed :=
    congrArg (fun value : CoherentNamed => value.name) prepared.coordinate.image_second
  exact ⟨first.transport firstName.symm rfl,
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed equivalent).transport
      firstParameter.symm lastParameter.symm⟩

end StripCoordinate

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
