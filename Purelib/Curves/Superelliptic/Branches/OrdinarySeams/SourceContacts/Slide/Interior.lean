module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Slide
public import Purelib.RootIsolation.Power.MeshCoords.InteriorArc
public import Purelib.Approximation.Gaussian.Equivalence

/-! # Two native face pieces meeting at a sliding original exterior contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Power.Frame.Preparation.Region.Budget
open Mesh.Coordinates
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceEdge (UnitClocks)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth} {exteriors : refined.Exteriors}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

variable {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
  {retained : Coordinates sewing leafCoordinates} {index : Fin sewing.candidates.length}
  {sheet : Fin degree.value} {time : Rational} {unit : 0 ≤ time ∧ time ≤ 1}

/-- Approach the shared point in the first original face from its fixed interior clocks.

The saved native side query supplies both coordinates and the exact
terminal reading. The same original leaf and incoming sheet supply
every intermediate query.
-/
public def firstInteriorPiece (contact : ContactAt sewing leafCoordinates retained index)
    (junction : contact.QueryPair sheet time unit)
    (parameter : Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :=
  let cell := (sewing.candidateAt index).first.face
  let original := cells.get cell
  let budget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor chosenDepth
  let mesh := refined.mesh cell
  let coordinates := leafCoordinates.get cell
  let position := contact.firstModelPosition sheet
  let side := contact.firstLocation.2.val
  let reversed := contact.seam.first.2.val
  let clocks : UnitClocks := ⟨(sideOuter side reversed time, sideInner side reversed time),
    sideOuter_inside side reversed unit, sideInner_inside side reversed unit⟩
  let endpoint : QueryAt.AtClocks budget mesh coordinates position clocks := junction.firstQuery
  QueryAt.prepareInteriorArc budget mesh coordinates position endpoint parameter inside

/-- Leave the shared point in the second original face, following its transported sheet.

The departing piece uses the opposite section of the same original
clock, and its first reading comes from the actual second side query.
Its far endpoint keeps its own fixed interior clocks.
-/
public def lastInteriorPiece (contact : ContactAt sewing leafCoordinates retained index)
    (junction : contact.QueryPair sheet time unit)
    (parameter : Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :=
  let cell := (sewing.candidateAt index).last.face
  let original := cells.get cell
  let budget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor chosenDepth
  let mesh := refined.mesh cell
  let coordinates := leafCoordinates.get cell
  let position := contact.lastModelPosition sheet
  let side := contact.lastLocation.2.val
  let reversed := contact.seam.last.2.val
  let opposite := Mesh.EdgeBank.Entry.orientedTime_inside true unit
  let clocks : UnitClocks := ⟨(sideOuter side reversed (1 - time), sideInner side reversed (1 - time)),
    sideOuter_inside side reversed opposite, sideInner_inside side reversed opposite⟩
  let endpoint : QueryAt.AtClocks budget mesh coordinates position clocks := junction.lastQuery
  QueryAt.prepareInteriorArc budget mesh coordinates position endpoint (1 - parameter)
    (Mesh.EdgeBank.Entry.orientedTime_inside true inside)

/-- The first piece ends with the actual first native input and inverse programs. -/
public theorem firstInteriorPiece_programs (contact : ContactAt sewing leafCoordinates retained index)
    (junction : contact.QueryPair sheet time unit) :
    let first := contact.firstInteriorPiece junction 1 (by decide)
    first.input = junction.firstQuery.input ∧ first.geometric = junction.firstQuery.geometric :=
  let cell := (sewing.candidateAt index).first.face
  let original := cells.get cell
  let budget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor chosenDepth
  let mesh := refined.mesh cell
  let coordinates := leafCoordinates.get cell
  let position := contact.firstModelPosition sheet
  let side := contact.firstLocation.2.val
  let reversed := contact.seam.first.2.val
  let clocks : UnitClocks := ⟨(sideOuter side reversed time, sideInner side reversed time),
    sideOuter_inside side reversed unit, sideInner_inside side reversed unit⟩
  let endpoint : QueryAt.AtClocks budget mesh coordinates position clocks := junction.firstQuery
  QueryAt.prepareInteriorArc_programs (budget := budget) (mesh := mesh) (coordinates := coordinates)
    (position := position) (finish := clocks) endpoint

/-- The second piece starts with the actual transported native input and inverse programs. -/
public theorem lastInteriorPiece_programs (contact : ContactAt sewing leafCoordinates retained index)
    (junction : contact.QueryPair sheet time unit) :
    let last := contact.lastInteriorPiece junction 0 (by decide)
    last.input = junction.lastQuery.input ∧ last.geometric = junction.lastQuery.geometric :=
  let cell := (sewing.candidateAt index).last.face
  let original := cells.get cell
  let budget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor chosenDepth
  let mesh := refined.mesh cell
  let coordinates := leafCoordinates.get cell
  let position := contact.lastModelPosition sheet
  let side := contact.lastLocation.2.val
  let reversed := contact.seam.last.2.val
  let opposite := Mesh.EdgeBank.Entry.orientedTime_inside true unit
  let clocks : UnitClocks := ⟨(sideOuter side reversed (1 - time), sideInner side reversed (1 - time)),
    sideOuter_inside side reversed opposite, sideInner_inside side reversed opposite⟩
  let endpoint : QueryAt.AtClocks budget mesh coordinates position clocks := junction.lastQuery
  QueryAt.prepareInteriorArc_programs (budget := budget) (mesh := mesh) (coordinates := coordinates)
    (position := position) (finish := clocks) endpoint

/-- The actual first-piece endpoint and second-piece start agree through the saved geometric transition.

Both programs at the native join are the ones already held in the
simultaneously prepared pair. The input and inverse comparisons are
transported to those same readings.
-/
public def compareInteriorJoin (contact : ContactAt sewing leafCoordinates retained index)
    (junction : contact.QueryPair sheet time unit) :
    let first := contact.firstInteriorPiece junction 1 (by decide)
    let last := contact.lastInteriorPiece junction 0 (by decide)
    Equivalent first.input.toApproximation last.input.toApproximation ×
      Equivalent first.geometric.toApproximation last.geometric.toApproximation :=
  let first := contact.firstInteriorPiece_programs junction
  let last := contact.lastInteriorPiece_programs junction
  let same (a b : GeometricApproximation) := Equivalent a.toApproximation b.toApproximation
  ⟨Eq.mpr (congrArg₂ same first.1 last.1) junction.inputs_equivalent,
    Eq.mpr (congrArg₂ same first.2 last.2) junction.outputs_equivalent⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
