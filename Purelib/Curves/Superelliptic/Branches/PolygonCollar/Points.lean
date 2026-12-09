module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Basic
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent

/-! Original inner cap points and outer endpoint images are materialized
once at the retained collar count. Subsequent vertex queries read those
same coordinates and programs from the two original dependent spines. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

namespace Collar

/-- The original inner cap points and saved outer source-image pairs at every unchanged collar label.

This is an exact pair of the existing dependent containers. Each inner
entry keeps the actual original Cap.Point, including its inverse and
stored paired image. Each outer entry keeps the image of the supplied
EndpointBank source's same Progressive coordinate and original input.
-/
@[expose] public def VertexPoints (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (bank : BoundaryCurve.EndpointBank polygon) : Type 2 :=
  (DependentVector fun index : Fin polygon.joinedReadings.length =>
    PSigma fun inside :
        (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains (collar.inner index) =>
      Cap.Point overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index (collar.inner index) inside) ×
    DependentVector fun index : Fin polygon.joinedReadings.length =>
      {image : CoherentNamed × CoherentNamed // image = (bank.source index).coordinate.image}

/-- The complete original dependent-vector constructor specialized at an actual retained count. -/
private def PointBuilders (count : Nat) : Type 2 :=
  {family : Fin count → Type 1} → ((index : Fin count) → family index) → DependentVector family

/-- Materialize the admitted original cap points and supplied source-coordinate images once.

The actual numerical collar count seeds both complete original vector
builders before either callback runs. The neighborhood family and branch
index are retained outside both callbacks. Each inner entry prepares one
coordinate and one Cap.Point; each outer entry materializes only its
supplied source coordinate's paired image, without preparing an inverse.
-/
private def prepareVertexPoints (overlaps : BranchOverlaps cycle start square)
    {path : ParameterPath overlaps requested} (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (bank : BoundaryCurve.EndpointBank polygon) (charted : ChartContains polygon collar) :
    VertexPoints polygon collar bank :=
  let charts := overlaps.cap.neighborhoods
  let branch := (faces.holes[hole.val]'hole.isLt).index
  let original : PointBuilders collar.count := @DependentVector.ofFn.{1} collar.count
  let construct : PointBuilders polygon.joinedReadings.length :=
    Eq.ndrec (motive := PointBuilders) original collar.count_eq
  let inner := construct (fun index =>
    have inside : (charts.box branch).Contains (collar.inner index) := charted.inner_vertex polygon collar index
    let coordinate := charts.coordinate branch (collar.inner index) inside
    let retained := Cap.Point.ofCoordinate (neighborhoods := charts) (index := branch)
      (parameter := collar.inner index) coordinate
    (⟨inside, retained.val⟩ : PSigma fun proof : (charts.box branch).Contains (collar.inner index) =>
      Cap.Point charts branch (collar.inner index) proof))
  let outer := construct (fun index =>
    let prepared := bank.source index
    let input := (prepared.readings.overlap (BoundaryCurve.row polygon index)).input
    let coordinate := prepared.coordinate
    let image := Progressive.image (neighborhoods := charts) (index := branch) (input := input)
      (inside := fun stage => overlaps.cap.parameter_inside
        (prepared.readings.cap_inside (BoundaryCurve.row polygon index) stage)) coordinate
    (⟨image, rfl⟩ : {image : CoherentNamed × CoherentNamed // image = prepared.coordinate.image}))
  ⟨inner, outer⟩

namespace VertexPoints

variable {polygon : Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions} {bank : BoundaryCurve.EndpointBank polygon}

/-- The same stored admission proof places the original inner vertex in its original branch chart. -/
public theorem inner_inside (retained : VertexPoints polygon collar bank)
    (index : Fin polygon.joinedReadings.length) :
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains (collar.inner index) :=
  (retained.1.get index).1

/-- Read the original retained Cap.Point at the same inner vertex without preparing a coordinate. -/
@[expose] public def innerPoint (retained : VertexPoints polygon collar bank)
    (index : Fin polygon.joinedReadings.length) :
    Cap.Point overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index (collar.inner index)
      (retained.inner_inside index) := (retained.1.get index).2

/-- Read the same stored paired inner image directly from its original Cap.Point. -/
@[expose] public def innerImage (retained : VertexPoints polygon collar bank)
    (index : Fin polygon.joinedReadings.length) : CoherentNamed × CoherentNamed :=
  (retained.innerPoint index).image

/-- The stored inner image belongs to the same original retained inverse coordinate. -/
public theorem innerImage_eq (retained : VertexPoints polygon collar bank)
    (index : Fin polygon.joinedReadings.length) :
    retained.innerImage index = (retained.innerPoint index).coordinate.image :=
  (retained.innerPoint index).image_eq

/-- The stored inner y channel has the exact original rational inner-vertex parameter. -/
public theorem inner_parameter_eq (retained : VertexPoints polygon collar bank)
    (index : Fin polygon.joinedReadings.length) :
    (retained.innerImage index).2 = CoherentNamed.Coherence.exact (collar.inner index) :=
  (retained.innerPoint index).parameter_eq

/-- Read the already materialized paired image of the same original outer source preparation. -/
@[expose] public def outerImage (retained : VertexPoints polygon collar bank)
    (index : Fin polygon.joinedReadings.length) : CoherentNamed × CoherentNamed :=
  (retained.2.get index).val

/-- The stored outer image is exactly the supplied endpoint source coordinate's original image. -/
public theorem outerImage_eq (retained : VertexPoints polygon collar bank)
    (index : Fin polygon.joinedReadings.length) :
    retained.outerImage index = (bank.source index).coordinate.image :=
  (retained.2.get index).property

/-- The stored outer y channel is the same original geometric input's coherent program. -/
public theorem outer_parameter_eq (retained : VertexPoints polygon collar bank)
    (index : Fin polygon.joinedReadings.length) :
    (retained.outerImage index).2 = CoherentNamed.ofApproximation
      ((bank.source index).readings.overlap (BoundaryCurve.row polygon index)).input.toApproximation :=
  (congrArg Prod.snd (retained.outerImage_eq index)).trans
    (Progressive.image_second (bank.source index).coordinate)

end VertexPoints

namespace SeparatedBalancedPreparation

/-- The same finished automatic collar's chart certificate admits its unchanged retained local collar. -/
private theorem points_chart (G : SeparatedBalancedPreparation cycle overlaps requested) :
    ChartContains G.polygon G.collar := by
  let polygon := G.polygon
  let directions := G.directions
  let collar := G.collar
  have original : ChartContains polygon G.result.1.val := G.result.1.property.2.2.2.1
  have same : G.result.1.val = collar := G.result_collar
  exact Eq.mp (congrArg (fun retained : Collar polygon directions => ChartContains polygon retained) same) original

/-- Retain all original inner cap points and supplied original outer source images once.

The same automatic preparation derives admission internally. It passes
its actual saved collar count, polygon, collar and supplied endpoint bank
to the one finite materializer. No G, path, polygon, collar, endpoint bank
or outer inverse cache is constructed by this operation.
-/
public def preparePoints (overlaps : BranchOverlaps cycle start square)
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    (bank : BoundaryCurve.EndpointBank G.polygon) :
    VertexPoints G.polygon G.collar bank :=
  prepareVertexPoints overlaps G.polygon G.collar bank (points_chart G)

end SeparatedBalancedPreparation

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
