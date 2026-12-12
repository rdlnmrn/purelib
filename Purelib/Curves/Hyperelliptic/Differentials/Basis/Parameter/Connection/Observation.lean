module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Connection
public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.PrimitivePath
import Purelib.Data.Rat.AccuracyRequest

open Purelib.Roots

/-! Returning-path observations of exact connection primitives. -/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

open Purelib.Data.Rat (AccuracyRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients (Jet)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Roots
open Purelib.Roots.OwnerTraceReadings (Owner OwnerJoin)

variable {genus : Nat} (family : GaussianBivariate) (parameter : Canonical)
    (fibre : Parameter.Fibre (genus := genus) family parameter) (jet : Jet fibre.val)

variable
    (preparation : Preparation fibre.val.polynomial fibre.val.squarefree)

namespace ConnectionBank

variable {family parameter fibre jet preparation}
    {leading : EvenLeading family parameter fibre}
    (bank : ConnectionBank family parameter fibre jet preparation leading)

variable {base : Canonical} {start finish : Owner (fibre.val.polynomial.eval base)}
    (path : OwnerTracePath.OwnerPath fibre.val.polynomial base start base finish)
    (join : OwnerJoin finish start) (request : Fin (2 * genus) → AccuracyRequest)

/-- Observe both exact primitives of every original row on the same retained returning owner path.

Each row consumes its stored algebraic reduction and its own request.
The original closing join belongs to the path, independently of the row.
-/
def observePrimitives :
    DependentVector (fun index : Fin (2 * genus) =>
      Reduced.PrimitiveObservations (bank.row index).1 path join (request index)) :=
  DependentVector.ofFn (fun index => Reduced.observePrimitives (bank.row index).1 path join (request index))

/-- Read the original exact observation at every original bounded row index. -/
theorem observePrimitives_get (index : Fin (2 * genus)) :
    (bank.observePrimitives path join request).get index =
      Reduced.observePrimitives (bank.row index).1 path join (request index) :=
  DependentVector.ofFn_get _ index

end ConnectionBank

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

end
