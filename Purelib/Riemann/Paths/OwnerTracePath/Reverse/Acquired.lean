module

public import Purelib.Riemann.Paths.OwnerTracePath.Reverse

/-! # Exact acquired owner paths and their reverse payments -/

public section

namespace Purelib.Riemann.Paths.OwnerTracePath.OwnerLink

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Paths.OwnerTraceReadings (OwnerJoin ownerName)
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)

/-- Reverse the stationary link of a given original acquired join.

The exact acquisition equation identifies the two intrinsic lower bounds.
Reversal uses the original symmetric comparison and the same two retained
tails.
-/
def stationaryAcquiredReverse (polynomial : CoefficientPolynomial) (point : Canonical)
    {first last : Owner (polynomial.eval point)}
    {agrees : NamedEquivalent (ownerName first) (ownerName last)}
    (retained : {value : OwnerJoin first last // value = OwnerJoin.acquire first last agrees}) :
    ReverseData (stationary polynomial point retained.val) :=
  let lower := (congrArg (fun join : OwnerJoin first last => join.leftTail.lower) retained.property).trans
    ((OwnerJoin.acquire_lower_eq first last agrees).trans
      (congrArg (fun join : OwnerJoin first last => join.rightTail.lower) retained.property).symm)
  stationaryReverseData point retained.val lower ⟨retained.val.symm lower, rfl⟩

end Purelib.Riemann.Paths.OwnerTracePath.OwnerLink

namespace Purelib.Riemann.Paths.OwnerTracePath.OwnerPath

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)

variable {polynomial : CoefficientPolynomial} {start middle finish : Canonical}
    {source : Owner (polynomial.eval start)} {center : Owner (polynomial.eval middle)}
    {target : Owner (polynomial.eval finish)}

/-- A materialized owner path with executable reversals and an equality to the original owner path. -/
abbrev WithReversals (original : OwnerPath polynomial start source finish target) :=
  (forward : {value : OwnerPath polynomial start source finish target // value = original}) × Reversals forward.val

/-- Append two materialized paths and their reverse payments at the original meeting owner.

Both readback equalities use the exact supplied path values. Each original
link occurrence and its reverse operation stay paired in the resulting walk.
-/
def WithReversals.append
    {front : OwnerPath polynomial start source middle center} {back : OwnerPath polynomial middle center finish target}
    (before : WithReversals front) (after : WithReversals back) : WithReversals (front.append back) :=
  ⟨⟨before.1.val.append after.1.val, congrArg₂ OwnerPath.append before.1.property after.1.property⟩,
    Reversals.append before.1.val after.1.val before.2 after.2⟩

/-- Transport both original walks across exact equalities of the two nominal endpoint owners. -/
def WithReversals.reindexOwners
    {path : OwnerPath polynomial start source finish target}
    {first : Owner (polynomial.eval start)} {last : Owner (polynomial.eval finish)}
    (retained : WithReversals path) (first_eq : source = first) (last_eq : target = last) :
    WithReversals (path.reindexOwners first_eq last_eq) := by
  cases first_eq
  cases last_eq
  exact retained

/-- Traverse the retained reverse operations on the same original materialized path. -/
@[expose] def WithReversals.reversePath {path : OwnerPath polynomial start source finish target}
    (retained : WithReversals path) : OwnerPath polynomial finish target start source :=
  OwnerPath.reversePath retained.1.val retained.2

/-- Exact nominal endpoint transports exchange their roles on the original reversal. -/
theorem WithReversals.reversePath_reindexOwners
    {path : OwnerPath polynomial start source finish target}
    {first : Owner (polynomial.eval start)} {last : Owner (polynomial.eval finish)}
    (retained : WithReversals path) (first_eq : source = first) (last_eq : target = last) :
    (retained.reindexOwners first_eq last_eq).reversePath =
      retained.reversePath.reindexOwners last_eq first_eq := by
  cases first_eq
  cases last_eq
  rfl

/-- The actual stored joined reversal traverses exactly the original retained reverse walks. -/
theorem WithReversals.reversePath_append
    {front : OwnerPath polynomial start source middle center} {back : OwnerPath polynomial middle center finish target}
    (first : WithReversals front) (last : WithReversals back) :
    (first.append last).reversePath = last.reversePath.append first.reversePath :=
  OwnerPath.reversePath_append first.1.val last.1.val first.2 last.2

/-- Each literal reversed occurrence has the original two physical points in opposite order. -/
theorem reversePath_points {path : OwnerPath polynomial start source finish target}
    (paid : Reversals path) (index : Fin path.vertices.length) :
    let reverse := OwnerPath.reversePath path paid
    let position := reverseIndex path paid index
    (reverse.splitAt position.val).point = (path.splitAt index.succ.val).point ∧
      (reverse.splitAt position.succ.val).point = (path.splitAt index.val).point := by
  let reverse := OwnerPath.reversePath path paid
  let position := reverseIndex path paid index
  let original := Reversals.atLink path paid index
  let incoming := reverse.linkAt position
  have same := Occurs.unique incoming (original.link.reverse original.data) reverse position.val
    (linkAt_occurs reverse position) (reversePath_occurs path paid index)
  exact ⟨same.1, same.2.1⟩

end Purelib.Riemann.Paths.OwnerTracePath.OwnerPath

end
