module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Projection.Coverage
import Purelib.Algebra.FiniteSum.Fin

/-! # Signed curvature of the same original projected mesh rows and retained graph tags -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CornersBank

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Graph.Patch (triangleArea)
open Graph.Patch.Boundary (Subedge)
open Graph.Patch.Boundary.Subedge (Arrangement sourceRetagCost)

variable {box : Box} {sourceInput targetInput : SectionInput box} {equation : Sparse Rational 3}
  {source : Prepared sourceInput equation} {target : Prepared targetInput equation}
  {sourceSize targetSize stripCount : Nat} {sourceDepth targetDepth : Nat}
  {sourceFaces : Fin sourceSize → Fin source.flat.faceCount}
  {targetFaces : Fin targetSize → Fin target.flat.faceCount}
  {firstBox lastBox : Box} {firstAxis lastAxis : Fin 3}
  {first : Graph.Patch equation firstBox firstAxis} {chart : Graph.Patch equation lastBox lastAxis}
  {triangles : Fin stripCount → Triangle} {sides : Fin stripCount → Fin 3}
  {edges : ∀ strip, Subedge first (triangles strip) (sides strip)}
  {firstRanges : DerivativeRanges equation firstBox} {residual : Rational}
  {bounds : ∀ strip, (edges strip).Bound firstRanges residual}
  {lastRanges : DerivativeRanges equation lastBox} {jet : PolynomialJet lastRanges}

/-- Read the coordinate-graph sum at the retained original first corner of each projected face. -/
@[expose] public def signedReading (bank : CornersBank source sourceFaces sourceDepth)
    (chart : Graph.Patch equation lastBox lastAxis) (jet : PolynomialJet lastRanges)
    (grid : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun face => triangleArea ((bank.get face).project chart) *
    chart.orientedFullTurnAt jet grid (((bank.get face).get 0).point)

/-- Compare the original projected graph readings using the same chart-consistent two-sided coverage.

All numerical tags are the retained original finite corner samples.
The target assignment provides the exact source-to-target retag
weights. Each source complement and target residue stays in its
original signed strip bank.
-/
public theorem abs_signedReading_sub_le_of_complements
    (left : CornersBank source sourceFaces sourceDepth) (right : CornersBank target targetFaces targetDepth)
    (chart : Graph.Patch equation lastBox lastAxis)
    (variation : PolynomialJet.PeriodVariation jet lastAxis) (grid : QuarterPeriod.Quadrature)
    (sourceInside : ∀ face, lastBox.Contains ((left.get face).get 0).point)
    (targetInside : ∀ face, lastBox.Contains ((right.get face).get 0).point)
    (scans : Arrangement (fun row => (left.get row).project chart) bounds chart
      (fun row => (right.get row).project chart))
    (complete : scans.Complete) (complements : scans.SourceComplements complete)
    (sourcesPaid : ∀ face, (complements.get face).boundary.residual = [])
    (targetStrips : scans.StripChecks complete) (targetPaid : ∀ strip, targetStrips.Complete strip)
    (residueComplete : (Arrangement.inspectSourceResidue complements).Complete)
    (sourceStrips : (Arrangement.inspectSourceResidue complements).StripChecks residueComplete)
    (sourcePaid : ∀ strip, sourceStrips.Complete strip) :
    let sourceTags := fun face => ((left.get face).get 0).point
    let targetTags := fun face => ((right.get face).get 0).point
    let stripFee := sumFin (fun strip => (bounds strip).area chart) * (chart.curvatureRange jet grid).val.magnitude
    ratAbs (right.signedReading chart jet grid - left.signedReading chart jet grid) ≤
      sumFin (sourceRetagCost (scans := scans.get) complete variation grid sourceTags targetTags) +
        stripFee + stripFee :=
  scans.abs_independentReading_sub_le_of_complements complete complements sourcesPaid targetStrips targetPaid
    residueComplete sourceStrips sourcePaid variation grid
    (fun face => ((left.get face).get 0).point) (fun face => ((right.get face).get 0).point)
    sourceInside targetInside

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CornersBank
