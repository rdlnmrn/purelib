module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Phase.Words.Seams
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Projection.Endpoints
import Purelib.Geometry.Rational.Affine

/-! # Normalize the two original affine-leg charts at their common root hinge -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge.Leg

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Progressive.Braid.Projected
open DirectionChange (Events Orders)

open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)

variable {family : Basic.DenseBivariate Canonical} {origin direction nextOrigin nextDirection : Canonical}
  {interval nextInterval : Interval.Bounds}
  {data : Prepared family origin direction interval} {next : Prepared family nextOrigin nextDirection nextInterval}
  {count : Nat} {fibre : RootFibre data interval.upper}
  {owners : OwnerFamily (data.polynomialAt interval.upper) count}
  {meeting : Affine.line origin direction interval.upper = Affine.line nextOrigin nextDirection nextInterval.lower}
  (leg : Leg fibre owners meeting next)

set_option genInjectivity false in
/-- The original two chart directions, indexed event table and all exact hinge normalization outcomes. -/
public structure NormalizedChange where
  /-- The incoming chart direction slope at the root hinge. -/
  initial : Rational
  /-- The outgoing chart direction slope at the root hinge. -/
  final : Rational
  /-- The exact paid endpoint ordering witness on the common hinge box. -/
  orders : Orders leg.hinge.commonBox initial final
  /-- The retained signed direction-change event table prepared from those endpoint orders. -/
  events : Events leg.hinge.commonBox initial final
  /-- The retained event table is literally `DirectionChange.prepare orders`. -/
  events_eq : events = DirectionChange.prepare orders
  /-- The complete hinge normalization outcome for the two chart directions and event table. -/
  normalization : RootHinge.Normalization leg.hinge orders events

/-- Use the two exact paid endpoint orders to classify and normalize the original junction once. -/
public def normalizeOrders (initial final : Rational) (orders : Orders leg.hinge.commonBox initial final) :
    leg.NormalizedChange :=
  let events := DirectionChange.prepare orders
  ⟨initial, final, orders, events, rfl, leg.hinge.normalize orders events⟩

/-- The original phase bank and its retained multiclass seam comparisons. -/
public abbrev SeamedChange :=
  (original : leg.NormalizedChange) × RefinedNormalization original.normalization

/-- Attach the seam comparisons to the same original normalized charts. -/
public def withSeams (original : leg.NormalizedChange) : leg.SeamedChange :=
  ⟨original, original.normalization.refineSeams⟩

/-- Compare the exact prior terminal chart with this leg's actual first retained chart. -/
public def junction (incoming : OwnerChart owners) : leg.SeamedChange :=
  let outgoing := leg.initialChart
  let orders := leg.hinge.directionOrders incoming.val incoming.property outgoing
  leg.withSeams (leg.normalizeOrders incoming.val outgoing.val orders)

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge.Leg

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootContinuation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Progressive.Braid.Projected
open DirectionChange (Events Orders)

variable {family : Basic.DenseBivariate Canonical} {origin direction nextOrigin nextDirection : Canonical}
  {interval nextInterval : Interval.Bounds}
  {data : Prepared family origin direction interval} {next : Prepared family nextOrigin nextDirection nextInterval}
  {meeting : Affine.line origin direction interval.upper = Affine.line nextOrigin nextDirection nextInterval.lower}
  (first : data.RootContinuation)
  (charts : RootFamilyTrace.Projected first.budget (data.polynomialAt interval.lower).natDegree
    first.trace first.initialFibre)
  (leg : RootHinge.Leg first.terminalFibre first.terminal.val meeting next)

/-- The complete original chart comparison at the first original affine-leg junction. -/
public abbrev NormalizedChange := leg.NormalizedChange

/-- Normalize the actual junction, retaining the complete event bank and all original unresolved collar outcomes. -/
public def normalizeChange : Option (NormalizedChange first leg) :=
  (first.ordersTo charts leg).map fun found => leg.normalizeOrders found.1 found.2.1 found.2.2.down

/-- Composing two option readings retains the exact pointwise readback. -/
private theorem option_readback {Alpha Beta Gamma : Type _} (value : Option Alpha)
    {build : Alpha → Beta} {read : Beta → Gamma} {original : Alpha → Gamma}
    (agree : ∀ item, read (build item) = original item) :
    (value.map build).map read = value.map original := by
  cases value with
  | none => rfl
  | some item => exact congrArg some (agree item)

/-- Projecting the normalized junction recovers the original two chart slopes and exact signed event table. -/
public theorem normalizeChange_events :
    (first.normalizeChange charts leg).map (fun found => ⟨found.initial, found.final, found.events⟩) =
      first.changeTo charts leg := by
  have original := changeTo_eq (meeting := meeting) first charts leg
  apply Eq.trans _ original.symm
  unfold normalizeChange
  exact option_readback _ (fun _ => rfl)

/-- The original junction and its reconstructed word comparison on all paid neighboring phase seams. -/
public abbrev SeamedChange := leg.SeamedChange

/-- Compare the actual two-leg junction again only where adjacent phase cuts give smaller original collars. -/
public def normalizeChangeWithSeams : Option (SeamedChange first leg) :=
  (first.normalizeChange charts leg).map leg.withSeams

/-- The identity option reading preserves the exact value. -/
private theorem option_read_id {Alpha : Type u} (value : Option Alpha) : value.map id = value := by
  cases value <;> rfl

/-- Refining the class seams keeps the exact original normalized junction and all its stored data. -/
public theorem normalizeChangeWithSeams_original :
    (first.normalizeChangeWithSeams charts leg).map Sigma.fst = first.normalizeChange charts leg := by
  unfold normalizeChangeWithSeams
  exact (option_readback _ (fun _ => rfl)).trans (option_read_id _)

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootContinuation
