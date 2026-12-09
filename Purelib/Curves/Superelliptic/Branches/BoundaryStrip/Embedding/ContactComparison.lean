module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Inputs
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Equivalence
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Rat.Fraction

/-!
# Compare saved strip inputs at the original boundary contact

The original same-time and endpoint operations consume the two supplied
strip streams at their unchanged indexed contact and unit fibre.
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
  {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

/-- The complete contact comparison over the same original polygon, count and supplied strip producer.

The producer value indexes both saved-stream identities. All original
bounded edge positions, source-time proofs and actual stream values remain
arguments of this exact function type; no alternate owner is introduced.
-/
private def RetainedContactInputsEquivalent {path : ParameterPath overlaps requested}
    (polygon : Polygon path) (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (produce : {index : Fin polygon.joinedReadings.length} → {time : Fraction.Rational} →
      {unit : 0 ≤ time ∧ time ≤ 1} → Preparation polygon index time unit →
      Fraction.Rational → GeometricApproximation) : Type 3 :=
  ∀ (_bank : {actual : EndpointBank polygon // actual = EndpointBank.ofPolygon polygon count count_eq})
    (first last : Fin polygon.joinedReadings.length)
    {u v : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atU : Preparation polygon first u uUnit)
    (atV : Preparation polygon last v vUnit)
    (firstFibre lastFibre : Fraction.Rational)
    (_firstFibreUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1)
    (_lastFibreUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1)
    (firstStream lastStream : GeometricApproximation)
    (_first_eq : firstStream = produce atU firstFibre)
    (_last_eq : lastStream = produce atV lastFibre)
    (_contact : Boundary.Contact polygon.joinedReadings_pos first last u v)
    (_fibres : firstFibre = lastFibre),
    NamedEquivalent firstStream.toApproximation.toNamed lastStream.toApproximation.toNamed

/-- Original contact compares saved streams through the supplied same-time and seam operations.

Both operations are complete original function values. The three contact
cases retain their original scalar decisions and compare the same saved
streams. Each seam constructs exactly its two original endpoint queries;
no request, stage selection or geometric preparation is added here.
-/
private def contact_equivalent_of_producer {path : ParameterPath overlaps requested}
    (polygon : Polygon path) (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (produce : {index : Fin polygon.joinedReadings.length} → {time : Fraction.Rational} →
      {unit : 0 ≤ time ∧ time ≤ 1} → Preparation polygon index time unit →
      Fraction.Rational → GeometricApproximation)
    (sameTime : ∀ {index : Fin polygon.joinedReadings.length} {time : Fraction.Rational}
      {firstUnit : 0 ≤ time ∧ time ≤ 1} {lastUnit : 0 ≤ time ∧ time ≤ 1}
      (first : Preparation polygon index time firstUnit) (last : Preparation polygon index time lastUnit)
      (fibre : Fraction.Rational) (_fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
      (firstStream lastStream : GeometricApproximation)
      (_first_eq : firstStream = produce first fibre) (_last_eq : lastStream = produce last fibre),
      NamedEquivalent firstStream.toApproximation.toNamed lastStream.toApproximation.toNamed)
    (seamComparison : ∀ (bank : EndpointBank polygon)
      (count : Nat) (count_eq : count = polygon.joinedReadings.length)
      (_bank_eq : bank = EndpointBank.ofPolygon polygon count count_eq)
      (index next : Fin polygon.joinedReadings.length)
      (_next_eq : next = Successor.cyclicSuccessor polygon.joinedReadings_pos index)
      (fibre : Fraction.Rational) (_fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
      (incomingStream outgoingStream : GeometricApproximation)
      (_incoming_eq : incomingStream = produce (bank.target index) fibre)
      (_outgoing_eq : outgoingStream = produce (bank.source next) fibre),
      NamedEquivalent incomingStream.toApproximation.toNamed outgoingStream.toApproximation.toNamed) :
    RetainedContactInputsEquivalent polygon count count_eq produce := by
  intro bank first last u v uUnit vUnit atU atV firstFibre lastFibre firstFibreUnit lastFibreUnit
    firstStream lastStream first_eq last_eq contact fibres
  cases fibres
  if same : first = last ∧ u = v then
    rcases same with ⟨rfl, rfl⟩
    exact sameTime atU atV firstFibre firstFibreUnit
      firstStream lastStream first_eq last_eq
  else if next : Successor.cyclicSuccessor polygon.joinedReadings_pos first = last ∧ u = 1 ∧ v = 0 then
    rcases next with ⟨neighbor, rfl, rfl⟩
    let incoming := produce (bank.val.target first) firstFibre
    let outgoing := produce (bank.val.source last) firstFibre
    let firstComparison := sameTime atU (bank.val.target first)
      firstFibre firstFibreUnit firstStream incoming first_eq rfl
    let seam := seamComparison bank.val count count_eq bank.property first last
      neighbor.symm firstFibre firstFibreUnit incoming outgoing rfl rfl
    let lastComparison := sameTime atV (bank.val.source last)
      firstFibre lastFibreUnit lastStream outgoing last_eq rfl
    exact firstComparison.trans (seam.trans lastComparison.symm)
  else
    have previous : Successor.cyclicSuccessor polygon.joinedReadings_pos last = first ∧ u = 0 ∧ v = 1 := by
      rcases contact with equal | forward | backward
      · exact (same equal).elim
      · exact (next forward).elim
      · exact backward
    rcases previous with ⟨neighbor, rfl, rfl⟩
    let incoming := produce (bank.val.target last) firstFibre
    let outgoing := produce (bank.val.source first) firstFibre
    let firstComparison := sameTime atU (bank.val.source first)
      firstFibre firstFibreUnit firstStream outgoing first_eq rfl
    let seam := seamComparison bank.val count count_eq bank.property last first
      neighbor.symm firstFibre firstFibreUnit incoming outgoing rfl rfl
    let lastComparison := sameTime atV (bank.val.target last)
      firstFibre lastFibreUnit lastStream incoming last_eq rfl
    exact firstComparison.trans (seam.symm.trans lastComparison.symm)

/-- The complete original contact comparison for the same prepared collar and saved strip streams.

This exact function view retains the original argument order, binder
modes, endpoint-bank identity and resulting named comparison. Its exposed
body adds no program, data owner or caller-supplied certificate.
-/
@[expose] public def ContactInputsEquivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Type 3 :=
  ∀ (_bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (first last : Fin G.polygon.joinedReadings.length)
    {u v : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atU : Preparation G.polygon first u uUnit)
    (atV : Preparation G.polygon last v vUnit)
    (firstFibre lastFibre : Fraction.Rational)
    (_firstFibreUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1) (_lastFibreUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1)
    (firstStream lastStream : GeometricApproximation)
    (_first_eq : firstStream = stripInput G atU firstFibre)
    (_last_eq : lastStream = stripInput G atV lastFibre)
    (_contact : Boundary.Contact G.polygon.joinedReadings_pos first last u v)
    (_fibres : firstFibre = lastFibre),
    NamedEquivalent firstStream.toApproximation.toNamed lastStream.toApproximation.toNamed

/-- Original boundary contact and equal unit fibre coefficients compare the two supplied strip streams.

The original producer and both original comparison operations are supplied
as function values. The generic contact dispatcher retains the original
three cases, endpoint queries and comparison schedules without expanding
the full prepared collar inside those dependent branches.
-/
public def stripInput_equivalent_of_contact
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : ContactInputsEquivalent G :=
  contact_equivalent_of_producer (overlaps := overlaps) (requested := G.samplingPreparation.budget)
    G.polygon G.collar.count G.collar.count_eq
    (stripInput (overlaps := overlaps) (requested := requested) G)
    (stripInput_same_time_equivalent (overlaps := overlaps) (requested := requested) G)
    (stripInput_seam_equivalent (overlaps := overlaps) (requested := requested) G)

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
