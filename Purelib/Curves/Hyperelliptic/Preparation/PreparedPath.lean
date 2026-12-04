module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
public import Purelib.Curves.Hyperelliptic.Family
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Path.Composition
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.RootIsolation.Owner.Family.Transport

/-! # Automatic finite preparation for admissible hyperelliptic parameter paths

Prepares any intrinsic `AdmissibleParameterPath` of a `RegularHyperellipticFamily`
(in either odd `2g + 1` or even `2g + 2` degree parity, `2 ≤ degree`) without
caller-supplied root frames, clearances, subdivisions, or braid words.

Every admissible leg is continued unconditionally through `RootHinge.Leg.build`
with total terminal owner-family transport and retained chart/phase/word
structures. A separate coefficient-first frontend checks raw affine legs and
returns either a certified prepared path or the first exact scalar obstruction.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Preparation

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
open Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge
open Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootContinuation
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)
open Purelib.RootIsolation.Owner.Family.Transport (castOwnerFamily)

/-- Continue an already-isolated labelled owner family along every leg of an admissible path without blocking. -/
def followAdmissible (family : RegularHyperellipticFamily) (degreeGeTwo : 2 ≤ family.degree)
    {count : Nat} {origin direction : Canonical} {interval : Interval.Bounds}
    {previous : Path.Prepared family.coefficients origin direction interval}
    (fibre : RootFibre previous interval.upper)
    (owners : OwnerFamily (previous.polynomialAt interval.upper) count) :
    {start finish : Canonical} → (path : AdmissibleParameterPath family start finish) →
    (arrival : Affine.line origin direction interval.upper = start) →
    (attempt : Following family.coefficients count fibre owners path.toRegularChain arrival) ×
      {terminal : OwnerFamily (Specialization.atInner finish family.coefficients) count //
        attempt.terminalOwners = some terminal}
  | _, _, .nil point _, arrival =>
    let attempt : Following family.coefficients count fibre owners (.nil point) arrival :=
      .nil fibre owners arrival
    ⟨attempt,
      ⟨castOwnerFamily (congrArg (fun p => Specialization.atInner p family.coefficients) arrival) owners,
        Following.terminalOwners_nil fibre owners arrival⟩⟩
  | _, _, .cons leg avoids meeting tail, arrival =>
    let retained := prepareLegRegular family leg avoids
    let built := Leg.build fibre owners (arrival.trans meeting) retained.property degreeGeTwo
    let rest := followAdmissible family degreeGeTwo built.terminalFibre built.terminalOwners tail rfl
    ⟨.continued retained built rest.1,
      ⟨rest.2.val, (Following.terminalOwners_continued retained built rest.1).trans rest.2.property⟩⟩

set_option genInjectivity false in
/-- Complete Stage-1 prepared data for an intrinsic admissible hyperelliptic parameter path.

For a stationary path, retains the regular fibre curve and its isolated branch
data. For a nonempty path, retains the total root continuation, projected
charts, unblocked hinge following, total terminal root owners, and the complete
chart/word transport (preserving any unpaid seam or triple obstruction if
`wordComparison` is `none`).
-/
inductive PreparedPath (family : RegularHyperellipticFamily) :
    {start finish : Canonical} → AdmissibleParameterPath family start finish → Type 3 where
  /-- Stationary regular fibre preparation with isolated branch owners. -/
  | stationary {point : Canonical} (inside : family.region point)
      (curve : {c : HyperellipticCurve family.genus //
        c.polynomial = Specialization.atInner point family.coefficients})
      (branches : BranchIsolation.Data curve.val) :
      PreparedPath family (.nil point inside)
  /-- Nonempty piecewise-affine path with total root continuation and chart transport. -/
  | chain {start finish : Canonical} (leg : AffineLeg)
      (avoids : LegAvoidsSingular family leg) (meeting : start = leg.startPoint)
      (tail : AdmissibleParameterPath family leg.finishPoint finish)
      (retained : {data : Path.Prepared family.coefficients leg.origin leg.direction leg.interval //
        data.Regular})
      (first : retained.val.RootContinuation)
      (charts : RootFamilyTrace.Projected first.budget
        (retained.val.polynomialAt leg.interval.lower).natDegree first.trace first.initialFibre)
      (following : Following family.coefficients
        (retained.val.polynomialAt leg.interval.lower).natDegree
        first.terminalFibre first.terminal.val tail.toRegularChain rfl)
      (terminalOwners : OwnerFamily (Specialization.atInner finish family.coefficients)
        (retained.val.polynomialAt leg.interval.lower).natDegree)
      (terminalOwners_eq : following.terminalOwners = some terminalOwners)
      (chartTransport : PathChartTransport first charts following) :
      PreparedPath family (.cons leg avoids meeting tail)

constructive_injectivity PreparedPath

/-- Total intrinsic Stage-1 preparation for any admissible hyperelliptic path of degree at least two.

Computes all scalar clearances, root bounds, step budgets, subdivisions, root
continuations, separating charts, hinge transitions, and terminal root owners
internally without any caller-supplied frames, clearances, or braid words.
-/
def preparePath (family : RegularHyperellipticFamily) (degreeGeTwo : 2 ≤ family.degree)
    {start finish : Canonical} (path : AdmissibleParameterPath family start finish) :
    PreparedPath family path :=
  match path with
  | .nil point inside =>
    let curve := family.fibre point inside
    .stationary inside curve (BranchIsolation.data curve.val)
  | .cons leg avoids meeting tail =>
    let retained := prepareLegRegular family leg avoids
    let first := retained.property.continueRootsWithProjections degreeGeTwo
    let followed := followAdmissible family degreeGeTwo first.1.terminalFibre first.1.terminal.val tail rfl
    let chartTransport := first.1.preparePathCharts first.2 followed.1
    .chain leg avoids meeting tail retained first.1 first.2 followed.1
      followed.2.val followed.2.property chartTransport

namespace PreparedPath

/-- Extract the certified Artin word comparison when every cell seam and simultaneous class is paid. -/
def words? {family : RegularHyperellipticFamily} {start finish : Canonical}
    {path : AdmissibleParameterPath family start finish} (prepared : PreparedPath family path) :
    Option (Σ count : Nat, WordComparison count) :=
  match prepared with
  | .stationary _ _ _ => some ⟨family.degree, ⟨[], ⟨[], .refl []⟩⟩⟩
  | .chain _ _ _ _ retained _ _ _ _ _ transport =>
    transport.words?.map (fun comparison => ⟨(retained.val.polynomialAt _).natDegree, comparison⟩)

/-- A stationary prepared path always yields the empty Artin word comparison. -/
theorem words?_stationary (family : RegularHyperellipticFamily) (degreeGeTwo : 2 ≤ family.degree)
    (point : Canonical) (inside : family.region point) :
    (preparePath family degreeGeTwo (.nil point inside)).words? =
      some ⟨family.degree, ⟨[], ⟨[], .refl []⟩⟩⟩ := by
  rfl

end PreparedPath

set_option genInjectivity false in
/-- Exact coefficient-first obstruction on a raw affine leg list. -/
structure RawLegObstruction (family : RegularHyperellipticFamily) (leg : AffineLeg) : Type 1 where
  /-- Coarse scalar preparation of the failing leg. -/
  coarse : Path.Prepared family.coefficients leg.origin leg.direction leg.interval
  /-- The retained coarse preparation is the canonical one for this leg. -/
  coarse_eq : coarse = Path.prepareCoarse family.coefficients leg.origin leg.direction leg.interval
  /-- Exact rational or named algebraic zero obstructing regularity on this leg. -/
  obstruction : coarse.ExactObstruction

constructive_injectivity RawLegObstruction

/-- Checked coefficient-first preparation for a single raw affine leg without an avoidance proof. -/
def checkLeg (family : RegularHyperellipticFamily) (leg : AffineLeg) :
    Sum {retained : Path.Prepared family.coefficients leg.origin leg.direction leg.interval //
      retained.Regular} (RawLegObstruction family leg) :=
  let coarse := Path.prepareCoarse family.coefficients leg.origin leg.direction leg.interval
  match coarse.inspectExact with
  | .inl regular => .inl regular
  | .inr obs => .inr ⟨coarse, rfl, obs⟩

end Purelib.Curves.Hyperelliptic.Preparation

end
