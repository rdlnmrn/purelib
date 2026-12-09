module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Embedding.ContactComparison
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Inputs
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Adjacent
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Fibres
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Curve
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Rat.Fraction

/-!
# Recover the original boundary contact from equivalent strip inputs

The ordered, adjacent and nonneighbor separation laws determine the
indexed contact. The comparison at that contact and the original fibre
injectivity determine equality of the fibre parameters.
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

/-- Equivalent unit strip inputs have exactly the original cyclic boundary contact and the same fibre parameter.

The complete proposition retains the actual prepared collar, endpoint
bank, bounded occurrences, arbitrary supplied preparations and both unit
fibre parameters. Contact is the original boundary relation on indexed
edge times; no new quotient or relation is introduced.
-/
@[expose] public def StripInputsEmbedded
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (_bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (first last : Fin G.polygon.joinedReadings.length)
    {u v : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atU : Preparation G.polygon first u uUnit)
    (atV : Preparation G.polygon last v vUnit)
    (firstFibre lastFibre : Fraction.Rational)
    (_firstFibreUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1)
    (_lastFibreUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1)
    (_same : NamedEquivalent (stripInput G atU firstFibre).toApproximation.toNamed
      (stripInput G atV lastFibre).toApproximation.toNamed),
    Boundary.Contact G.polygon.joinedReadings_pos first last u v ∧ firstFibre = lastFibre

/-- Named equivalence of original unit strip inputs determines their exact indexed contact and fibre.

Different times on the same edge select one original ordered request.
Adjacent edges use the internally paid seam theorem, and nonneighbors
use the saved global clearance. Once the original contact is known,
its same-fibre operational equivalence reduces fibre equality to the
original injectivity of one supplied prepared fibre.
-/
public theorem stripInput_contact_of_equivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : StripInputsEmbedded G := by
  intro bank first last u v uUnit vUnit atU atV firstFibre lastFibre firstFibreUnit lastFibreUnit same
  let path := G.retainedPath
  let polygon := G.polygon
  have contact : Boundary.Contact polygon.joinedReadings_pos first last u v := by
    by_cases positions : first = last
    · subst last
      have times : u = v := by
        by_cases times : u = v
        · exact times
        · let chord := BoundaryCurve.chord polygon first
          have member := BoundaryCurve.chord_mem polygon first
          rcases Basic.le_total u v with before | after
          · have ordered : u < v :=
              ⟨before, fun reverse => times (Basic.le_antisymm _ _ before reverse)⟩
            let request := path.curveDirectionRequest chord member v u ordered.ne'
            exact (stripInput_not_equivalent_of_lt G first atU atV ordered request
              firstFibre lastFibre lastFibreUnit same).elim
          · have ordered : v < u :=
              ⟨after, fun reverse => times (Basic.le_antisymm _ _ reverse after)⟩
            let request := path.curveDirectionRequest chord member u v ordered.ne'
            exact (stripInput_not_equivalent_of_lt G first atV atU ordered request
              lastFibre firstFibre firstFibreUnit same.symm).elim
      exact .inl ⟨rfl, times⟩
    · by_cases next : Successor.cyclicSuccessor polygon.joinedReadings_pos first = last
      · have firstOne : u = 1 := by
          by_cases endpoint : u = 1
          · exact endpoint
          · have below : u < 1 :=
              ⟨uUnit.2, fun reverse => endpoint (Basic.le_antisymm _ _ uUnit.2 reverse)⟩
            exact (stripInput_not_equivalent_of_adjacent G bank first last next.symm atU atV (.inl below)
              firstFibre lastFibre firstFibreUnit lastFibreUnit same).elim
        have lastZero : v = 0 := by
          by_cases endpoint : v = 0
          · exact endpoint
          · have positive : 0 < v :=
              ⟨vUnit.1, fun reverse => endpoint (Basic.le_antisymm _ _ reverse vUnit.1)⟩
            exact (stripInput_not_equivalent_of_adjacent G bank first last next.symm atU atV (.inr positive)
              firstFibre lastFibre firstFibreUnit lastFibreUnit same).elim
        exact .inr (.inl ⟨next, firstOne, lastZero⟩)
      · by_cases previous : Successor.cyclicSuccessor polygon.joinedReadings_pos last = first
        · have firstZero : u = 0 := by
            by_cases endpoint : u = 0
            · exact endpoint
            · have positive : 0 < u :=
                ⟨uUnit.1, fun reverse => endpoint (Basic.le_antisymm _ _ reverse uUnit.1)⟩
              exact (stripInput_not_equivalent_of_adjacent G bank last first previous.symm atV atU (.inr positive)
                lastFibre firstFibre lastFibreUnit firstFibreUnit same.symm).elim
          have lastOne : v = 1 := by
            by_cases endpoint : v = 1
            · exact endpoint
            · have below : v < 1 :=
                ⟨vUnit.2, fun reverse => endpoint (Basic.le_antisymm _ _ vUnit.2 reverse)⟩
              exact (stripInput_not_equivalent_of_adjacent G bank last first previous.symm atV atU (.inl below)
                lastFibre firstFibre lastFibreUnit firstFibreUnit same.symm).elim
          exact .inr (.inr ⟨previous, firstZero, lastOne⟩)
        · exact (stripInput_not_equivalent_of_nonneighbors G first last ⟨positions, next, previous⟩ atU atV
            firstFibre lastFibre firstFibreUnit lastFibreUnit same).elim
  have common := stripInput_equivalent_of_contact G bank first last atU atV firstFibre firstFibre
    firstFibreUnit firstFibreUnit (stripInput G atU firstFibre) (stripInput G atV firstFibre) rfl rfl contact rfl
  have samePrepared := common.symm.trans same
  have fibres : firstFibre = lastFibre := by
    by_cases equal : firstFibre = lastFibre
    · exact equal
    · exact (stripInput_not_equivalent_of_fibre_ne G bank.val atV firstFibre lastFibre equal samePrepared).elim
  exact ⟨contact, fibres⟩

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
