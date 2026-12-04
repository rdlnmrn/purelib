module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Projection
import Purelib.Geometry.Rational.Affine

/-! # Actual endpoint chart readings on original affine legs -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational
open Box.Rotation (Before)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}

/-- A literal chart slope and its original strict order on a labelled root-owner family. -/
public abbrev OwnerChart {polynomial : CoefficientPolynomial} {count : Nat}
    (owners : OwnerFamily polynomial count) :=
  {slope : Rational // ∀ left right : Fin count, left ≠ right →
    Before slope (owners.owner left).box (owners.owner right).box ∨
    Before slope (owners.owner right).box (owners.owner left).box}

/-- The paid original schedule covers its lower endpoint, even for a stationary leg. -/
private theorem schedule_nonempty {bounds : data.RootBounds}
    {movement : Specialization.Movement family bounds.parameterBox bounds.fibreBox} {floor : Rational}
    (schedule : RootSchedule bounds movement floor) :
    schedule.parts ≠ [] := by
  intro absent
  obtain ⟨part, member, _⟩ := schedule.covers (parameter := interval.lower) ⟨le_rfl, interval.valid⟩
  exact List.not_mem_nil (absent ▸ member)

/-- Read an already certified present option once. -/
private def readChart {Alpha : Type u} (value : Option Alpha) (present : value ≠ none) : Alpha :=
  match value with
  | .none => (present rfl).elim
  | .some chart => chart

/-- Reading a certified present option restores the same original option. -/
private theorem readChart_eq {Alpha : Type u} (value : Option Alpha) (present : value ≠ none) :
    some (readChart value present) = value := by
  cases value with
  | none => exact (present rfl).elim
  | some chart =>
    unfold readChart
    rfl

/-- Read the last actual chart at the original first leg's literal terminal owners. -/
public def RootContinuation.terminalChart (first : data.RootContinuation)
    (charts : RootFamilyTrace.Projected first.budget (data.polynomialAt interval.lower).natDegree
      first.trace first.initialFibre) : OwnerChart first.terminal.val :=
  let retained := readChart charts.lastChart (charts.lastChart_present (schedule_nonempty first.schedule))
  Eq.mpr (congrArg (fun frame => OwnerChart frame.val) first.terminal_trace) retained

namespace RootHinge

variable {nextOrigin nextDirection : Canonical} {nextInterval : Interval.Bounds}
  {next : Prepared family nextOrigin nextDirection nextInterval} {count : Nat}
  {previousFibre : RootFibre data interval.upper} {owners : OwnerFamily (data.polynomialAt interval.upper) count}
  {meeting : Affine.line origin direction interval.upper = Affine.line nextOrigin nextDirection nextInterval.lower}

/-- The original first chart on the paid hinge start, independently of the leg's physical displacement. -/
public def Leg.initialChart (leg : Leg previousFibre owners meeting next) : leg.hinge.target.EndpointChart :=
  readChart leg.charts.firstChart (leg.charts.firstChart_present (schedule_nonempty leg.schedule))

/-- The initial chart reads back exactly the already retained first chart of the original paid trace. -/
public theorem Leg.initialChart_eq (leg : Leg previousFibre owners meeting next) :
    some leg.initialChart = leg.charts.firstChart := by
  unfold initialChart
  exact readChart_eq _ _

/-- The actual outgoing terminal chart stays indexed by the exact original label owner family. -/
public def Leg.terminalChart (leg : Leg previousFibre owners meeting next) : OwnerChart leg.terminalOwners :=
  let retained := readChart leg.charts.lastChart (leg.charts.lastChart_present (schedule_nonempty leg.schedule))
  Eq.mpr (congrArg OwnerChart leg.terminalOwners_trace) retained

end RootHinge

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
