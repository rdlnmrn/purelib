module

public import Purelib.RootIsolation.Progressive.Power.Unit.Vertex
public import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Preparation
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Localization
import Purelib.Riemann.RootContinuation.CoherentRoot.Family
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box

open Purelib.RootIsolation.Progressive.Power.Frame

/-!
# Retained root and product stages at one original unit vertex

The original vertex supplies its actual robust frame. One complete canonical
preparation, one original Family and the factor-independent robust root,
owner and source caches are retained before a phase factor is known. A later
product stage consumes those same saved values and the supplied common factor;
neither frame preparation nor root-family construction is repeated.
-/

public section

namespace Purelib.Geometry.Gaussian.UnitCircle.Basic.UnitVertex

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial.Dense.Gaussian.Bounds

set_option genInjectivity false in
/-- The actual robust frame and one canonical root-cache family at the same original unit vertex.

Both preparations retain their original frame identities. The supplied
positive degree fixes the original root occurrences. Canonical and robust
root entries keep their actual CertifiedName, output and root-state cache;
the robust owner/source vectors are materialized before phase selection.
-/
structure Prepared (vertex : UnitVertex) (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) : Type 2 where
  /-- The same stored robust frame, retaining its original complete identity. -/
  frame : {actual : Progressive.Chamber.Frame.ChamberFrame // actual = vertex.frame degree degreeTwo}
  /-- The same saved canonical frame, input, elimination and complete isolation. -/
  canonical : Preparation.Prepared (nonzero_of_normSq_eq_one vertex.unit) degree degreeTwo
  /-- The original materialized root certificates without invoking their producer. -/
  roots : CoherentRoot.Family canonical.isolation.tracks
  /-- The factor-independent robust root programs and actual outputs saved before phase selection. -/
  robustRoots : Unit.Frame.Preparation.Roots (nonzero_of_normSq_eq_one vertex.unit) vertex.unit
    degree degreeTwo canonical
  /-- The materialized original local owners at the same saved robust-frame indices. -/
  sourceOwners : Vector.DependentVector (fun index : frame.val.Index =>
    Owner.Local.Preparation.Prepared (frame.val.owner index))
  /-- The same source states retained inside those pre-phase robust root entries. -/
  sourceStates : Vector.DependentVector (fun index : Fin degree.value => Power.Unit.Source.Preparation.Prepared
    (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo index)

/-- Prepare the original vertex's complete isolation and original root family once.

The same input and elimination feed the canonical frame and its localization.
The actual polynomial and ambient are bound before Family materialization;
the saved robust frame is an independent original frame value, not a replacement
owner family assembled from pointwise equations.
-/
def prepare (vertex : UnitVertex) (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) :
    Prepared vertex degree degreeTwo :=
  let nonzero := nonzero_of_normSq_eq_one vertex.unit
  let polynomial := Power.Gaussian.rootPolynomial vertex.value degree
  let ambient := RootRadius.Box.largeSquareBox polynomial
  let input := Power.Isolation.isolationInput nonzero degree degreeTwo
  let localized := Residual.Global.Assignment.Preparation.ofInput input
  let canonical := Frame.Preparation.fromCachedIsolation nonzero degree degreeTwo input rfl
    localized.elimination localized.elimination_eq localized.output localized.output_eq
  let roots : CoherentRoot.Family (polynomial := polynomial) (ambient := ambient) canonical.isolation.tracks :=
    CoherentRoot.Family.ofTracks (polynomial := polynomial) (ambient := ambient)
      input.degreePositive canonical.isolation.tracks
  let frame := vertex.frame degree degreeTwo
  let robustRoots := Unit.Frame.Preparation.prepareRoots nonzero vertex.unit degree degreeTwo canonical
  let ownerCount := frame.degree
  let owners := Vector.DependentVector.ofFn (fun index : Fin ownerCount =>
    Unit.Frame.Preparation.fromOwner nonzero vertex.unit degree degreeTwo index
      (robustRoots.get (Fin.cast
        (Unit.Frame.robustChamberFrame_degree nonzero vertex.unit degree degreeTwo) index)).owned.1)
  let sources := Vector.DependentVector.ofFn (fun index : Fin degree.value =>
    (robustRoots.get index).owned.1.source)
  ⟨⟨frame, rfl⟩, canonical, roots, robustRoots, owners, sources⟩

namespace Prepared

variable {vertex : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- The stored robust frame has the original displayed root degree. -/
theorem frame_degree (prepared : Prepared vertex degree degreeTwo) : prepared.frame.val.degree = degree.value :=
  (congrArg Progressive.Chamber.Frame.ChamberFrame.degree prepared.frame.property).trans
    (Unit.Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo)

/-- Transport an actual saved robust-frame occurrence to the same original power-degree occurrence. -/
@[expose] def degreeIndex (prepared : Prepared vertex degree degreeTwo) (index : prepared.frame.val.Index) :
    Fin degree.value := Fin.cast prepared.frame_degree index

/-- Both original product families at one saved vertex with the same actual factor.

The canonical family owns its saved localization and selections. Each robust
entry retains its actual source, owner, track, CertifiedName, output and
product, together with the original canonical product-owner identity.
-/
@[expose] def Products (prepared : Prepared vertex degree degreeTwo) (factor : GeometricApproximation) : Type 2 :=
  (canonical : Preparation.Prepared.Products prepared.canonical prepared.roots factor) ×
    Unit.Frame.Preparation.Products (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo
      prepared.canonical prepared.roots factor canonical

/-- Materialize canonical and robust products from the same already saved vertex preparation.

The actual vertex is an executable value argument. The supplied factor and
unit equation are forwarded unchanged to both original product builders,
whose actual results are retained together with their original parents.
-/
def prepareProducts (vertex : UnitVertex) (prepared : Prepared vertex degree degreeTwo)
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) : Products prepared factor :=
  let canonical := Preparation.Prepared.prepareProducts prepared.canonical prepared.roots factor unit
  let robust := Unit.Frame.Preparation.prepareProducts (nonzero_of_normSq_eq_one vertex.unit) vertex.unit
    degree degreeTwo prepared.canonical prepared.roots factor canonical unit
      (fun index => prepared.robustRoots.get index)
  ⟨canonical, robust⟩

namespace Products

variable {prepared : Prepared vertex degree degreeTwo} {factor : GeometricApproximation}

/-- Read the actual saved canonical products and their original localization. -/
@[expose] def canonical (products : Products prepared factor) :
    Preparation.Prepared.Products prepared.canonical prepared.roots factor := products.1

/-- Read the same stored robust products paired with those actual canonical products. -/
@[expose] def robust (products : Products prepared factor) :
    Unit.Frame.Preparation.Products (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo
      prepared.canonical prepared.roots factor products.canonical := products.2

/-- Read a canonical product at the same saved robust-frame occurrence. -/
@[expose] def canonicalEntry (products : Products prepared factor) (index : prepared.frame.val.Index) :
    Preparation.Prepared.ProductEntry prepared.canonical prepared.roots products.canonical.1.val factor
      (prepared.degreeIndex index) :=
  Preparation.Prepared.Products.get products.canonical (prepared.degreeIndex index)

/-- Read a robust product and all its saved owners at the same actual frame occurrence. -/
@[expose] def robustEntry (products : Products prepared factor) (index : prepared.frame.val.Index) :
    Unit.Frame.Preparation.ProductEntry (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo
      prepared.canonical prepared.roots factor products.canonical (prepared.degreeIndex index) :=
  Unit.Frame.Preparation.Products.get products.robust (prepared.degreeIndex index)

/-- Transport the same saved products with their exact prepared parent along a unit-vertex equality.

Only the original dependent index changes. Both product families and all
root/output/localization caches are the supplied actual values.
-/
@[expose] def castVertex {first last : UnitVertex} (same : first = last)
    (prepared : Prepared first degree degreeTwo) (products : Products prepared factor) :
    Products (Eq.mp (congrArg (fun vertex : UnitVertex => Prepared vertex degree degreeTwo) same) prepared) factor := by
  cases same
  exact products

/-- The actual robust and canonical products retain their original equal selected owner indices. -/
theorem ownerIndex_eq (products : Products prepared factor) (index : prepared.frame.val.Index) :
    Power.Localization.ownerIndex (Unit.Frame.Preparation.ProductEntry.selection (products.robustEntry index)) =
      Power.Localization.ownerIndex
        (Preparation.Prepared.Products.selection products.canonical (prepared.degreeIndex index)) :=
  Unit.Frame.Preparation.ProductEntry.ownerIndex_eq (products.robustEntry index)

end Products

end Prepared

end Purelib.Geometry.Gaussian.UnitCircle.Basic.UnitVertex

end
