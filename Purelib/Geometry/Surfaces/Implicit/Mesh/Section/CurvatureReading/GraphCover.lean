module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Graph
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph
-- Read the existing anchor's exact certified test equality from its patch.
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Section
import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial

/-! # Signed curvature comparison through the original accepted graph cover -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (CellChart PartitionCover)
open Purelib.Integration.Partition renaming Interval → Cell

namespace FaceLift.CurvatureObservation.Sample.GraphReference

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared face weights}
  {ranges : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet ranges} {quarter : QuarterPeriod.Quadrature} {clock : Nat} {scale chord : Cell}
  {request : NeighborhoodScale equation box}

/-- Compare one unchanged native tag with its original tetrahedron's accepted graph.

The original sample keeps its native crossing and signed radial weight.
The whole-cell coverage transports containment from that exact sample.
Repeated tags can consume the same graph derivative cache.
-/
public def ofCellChart (sample : Sample seed jet quarter clock scale chord)
    (chart : CellChart request (input.partition.leaves.get (divNat seed.cell)) (modNat seed.cell))
    {graphRanges : DerivativeRanges equation chart.val.box} (graphJet : PolynomialJet graphRanges) :
    GraphReference sample chart.val.box chart.val.normal :=
  let anchor := chart.val
  let patch := anchor.patch
  have insideCell : (input.partition.leaves.get (divNat seed.cell)).Contains sample.crossing.point :=
    (congrArg (fun cell => input.partition.leaves.get (divNat cell)) sample.cell_eq) ▸ sample.crossing.inside_cell
  let inside := chart.property.contains insideCell
  let term := sample.graphTerm patch graphJet
  let fee := sample.graphAllowance patch graphJet inside
  ⟨patch, anchor.certificate_tests, inside, graphRanges, graphJet, term, rfl, fee.val, fee.property⟩

end FaceLift.CurvatureObservation.Sample.GraphReference

namespace CurvatureReading

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {depth clock : Nat} {quarter : QuarterPeriod.Quadrature}
  {request : NeighborhoodScale equation box}

/-- Read the original face's one checked graph and share its derivative bank across every native radial tag. -/
private def coveredFace (reading : CurvatureReading prepared depth clock quarter)
    (cover : PartitionCover request prepared.sections) (face : Fin prepared.flat.faceCount) :
    DependentVector (fun row : Fin (reading.faces.get face).2.cells.length =>
      DependentVector (fun column : Fin (reading.faces.get face).2.cells.length =>
        reading.GraphEntry face row column)) :=
  let original := reading.faces.get face
  let chart := original.1.chart cover
  let anchor := chart.val
  let ranges := DerivativeRanges.ofEquation equation anchor.box
  let jet := PolynomialJet.ofRanges ranges
  DependentVector.ofFn fun row => DependentVector.ofFn fun column =>
    let sample := (original.2.samples.get row).get column
    ⟨anchor.box, anchor.normal, .certified (.ofCellChart sample chart jet)⟩

/-- Build the original signed graph attempts using only the retained cover and the original samples.

The chart is looked up at the original face's packed tetrahedron index.
All radial samples retain that same cell, and its checked geometric
containment admits them to the chart with no new graph tests.
-/
public def graphCoverAttempts (reading : CurvatureReading prepared depth clock quarter)
    (cover : PartitionCover request prepared.sections) (parallel : Bool := false) : reading.GraphAttempts :=
  (curvatureFaces parallel (reading.coveredFace cover)).val

/-- Reading a covered entry keeps its exact original face and two native tag indices. -/
private theorem graphCoverAttempts_get (reading : CurvatureReading prepared depth clock quarter)
    (cover : PartitionCover request prepared.sections) (parallel : Bool) (face : Fin prepared.flat.faceCount)
    (row column : Fin (reading.faces.get face).2.cells.length) :
    (reading.graphCoverAttempts cover parallel).atTag face row column =
      ((reading.coveredFace cover face).get row).get column := by
  rw [GraphAttempts.atTag_eq]
  unfold graphCoverAttempts
  rw [(curvatureFaces parallel (reading.coveredFace cover)).property, DependentVector.ofFn_get]

/-- Each retained native tag uses the exact graph certificate from its original tetrahedron. -/
public theorem graphCoverAttempts_patch (reading : CurvatureReading prepared depth clock quarter)
    (cover : PartitionCover request prepared.sections) (parallel : Bool) (face : Fin prepared.flat.faceCount)
    (row column : Fin (reading.faces.get face).2.cells.length) :
    let original := (reading.faces.get face).1.chart cover
    let checked := (reading.graphCoverAttempts cover parallel).atTag face row column
    let patch : Option (Σ graphBox : Box, Σ normal : Fin 3, Graph.Patch equation graphBox normal) :=
      match checked.inspection with
      | .certified reference => some ⟨checked.graphBox, checked.normal, reference.patch⟩
      | _ => none
    patch = some ⟨original.val.box, original.val.normal, original.val.patch⟩ := by
  dsimp only
  rw [graphCoverAttempts_get]
  unfold coveredFace
  rw [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- Containment from the original cover supplies a signed graph receipt at every retained native tag. -/
public theorem graphCoverAttempts_accepted (reading : CurvatureReading prepared depth clock quarter)
    (cover : PartitionCover request prepared.sections) (parallel : Bool) :
    (reading.graphCoverAttempts cover parallel).Accepted := by
  intro face row column
  rw [graphCoverAttempts_get]
  unfold coveredFace
  rw [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact True.intro

/-- Compare the whole signed native reading with pullbacks through its already certified graph cover. -/
public def compareGraphCover (reading : CurvatureReading prepared depth clock quarter)
    (cover : PartitionCover request prepared.sections) (parallel : Bool := false) :
    GraphComparison reading (reading.graphCoverAttempts cover parallel) :=
  GraphComparison.ofAccepted (reading.graphCoverAttempts cover parallel)
    (reading.graphCoverAttempts_accepted cover parallel)

end CurvatureReading

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
