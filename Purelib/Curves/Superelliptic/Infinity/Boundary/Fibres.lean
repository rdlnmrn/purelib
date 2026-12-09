module

public import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid

import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.Curves.Superelliptic.Branches.Mesh.Sides
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Retained infinity matching along the ordinary frame

Each native vertex position keeps its original affine point, its paid
exterior bound and the complete infinity-to-ordinary matching. The ordered
source and successor readbacks refer to those same retained matchings.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Vertices)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}

namespace OuterRadius

variable {extra : Option (List Rat.Fraction.Rational)}

/-- Original parameter inputs and their acquired complete ordinary fibre matching at one actual point.

The exact branch retains either the genuine reciprocal input or the
complete higher-power root family. Its same ordinary outputs, independent
comparison states and original component labels remain stored alongside
those original inputs, before any physical-face projection is selected.
-/
@[expose] def FibreAt (payment : OuterRadius retained extra) (point : Canonical)
    (outside : payment.radius.val ^ 2 ≤ normSq point) (requested : Nat) : Type _ :=
  (parameters : payment.Parameters point outside requested) ×
    match parameters with
    | PSum.inl ⟨_one, inputs⟩ => ReciprocalInputs.FibreMatchingAt inputs
    | PSum.inr ⟨_two, roots, inputs⟩ => ParameterRoots.FibreMatchingAt roots inputs

/-- Construct the original parameter branch and its same acquired ordinary fibre matching once.

The supplied paid radius and exact point bound select the genuine original
parameter operation. Each branch stores those same inputs with the ordinary
fibre and matching returned by its original constructor.
-/
public def prepareFibreAt (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (retained : ReciprocalPreparation charts rows start)
    {movementStart : Nat} (radius : ParameterRadius retained movementStart)
    (payment : OuterRadius retained radius.extraWidths) (payment_eq : payment = radius.payment)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point) (requested : Nat) :
    FibreAt payment point outside requested := by
  let parameters := prepareParameters curve prepared charts rows retained payment point outside requested
  match parameters with
  | PSum.inl ⟨one, inputs⟩ =>
    let matched := ReciprocalInputs.prepareFibreMatchingAt curve prepared charts rows retained
      payment point outside one inputs
    exact ⟨PSum.inl ⟨one, inputs⟩, matched⟩
  | PSum.inr ⟨two, roots, inputs⟩ =>
    let matched := ParameterRoots.prepareFibreMatchingAt curve prepared charts rows retained
      radius payment payment_eq point outside requested roots inputs
    exact ⟨PSum.inr ⟨two, roots, inputs⟩, matched⟩

end OuterRadius

namespace BoundaryGrid

variable {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {movementStart : Nat}

/-- One original native vertex position, its saved affine point and actual infinity-to-ordinary matching.

The point is retained with its exact source-key readback and its internally
derived paid exterior bound. The original matching is independent of a
physical face, so adjacent occurrences can consume this identical value
on their two actual per-face root-value caches.
-/
@[expose] def Fibre (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (index : Fin saved.sources.keys.length) (requested : Nat) : Type _ :=
  (point : {value : Canonical //
    value = (saved.occurrences.get (Fin.cast saved.sources.positions_length.symm index)).key.1 ∧
      saved.payment.radius.val ^ 2 ≤ normSq value}) ×
    OuterRadius.FibreAt saved.payment point.val point.property.2 requested

/-- The same original outer-frame preparation and one matching per actual native vertex position. -/
@[expose] def Fibres (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (requested : Nat) : Type _ :=
  {original : BoundaryGrid retained neighborhoods higher movementStart // original = saved} ×
    DependentVector (fun index : Fin saved.sources.keys.length => Fibre saved index requested)

/-- Materialize one actual infinity matching at every original native vertex position.

The same paid radius, source-occurrence table and finite extent are retained
before callbacks. Each callback reads the exact signed source endpoint,
derives eligibility from its actual unit-zero reading, and prepares only
that position's original parameter inputs and ordinary fibre matching.
-/
def prepareFibres (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (retained : ReciprocalPreparation charts rows start)
    {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (requested : Nat) :
    Fibres saved requested := by
  let count := saved.sources.keys.length
  let occurrences := saved.occurrences
  let table := DependentVector.ofFn (size := count) fun index =>
    let source := Fin.cast saved.sources.positions_length.symm index
    let actual := occurrences.get source
    let point := actual.key.1
    have read : actual.point 0 = point :=
      (actual.point_eq 0).trans (Affine.line_zero actual.key.1 (actual.key.2 - actual.key.1))
    have lower := occurrences.point_norm_lower source (time := 0) (by constructor <;> decide)
    have atPoint : saved.framed.bank.radius ^ 2 ≤ normSq point :=
      Eq.mp (congrArg (fun value => saved.framed.bank.radius ^ 2 ≤ normSq value) read) lower
    have outside : saved.payment.radius.val ^ 2 ≤ normSq point :=
      Eq.mp (congrArg (fun value => value ^ 2 ≤ normSq point) saved.radius_eq) atPoint
    let fibre := OuterRadius.prepareFibreAt curve prepared charts rows retained saved.radius saved.payment
      saved.payment_eq point outside requested
    (⟨⟨point, rfl, outside⟩, fibre⟩ : Fibre saved index requested)
  exact ⟨⟨saved, rfl⟩, table⟩

namespace Fibres

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

/-- Read the same actual saved grid, physical mesh bank and ordered source caches. -/
@[expose] def original (fibres : Fibres saved requested) :
    BoundaryGrid retained neighborhoods higher movementStart := fibres.1.val

/-- The retained original preparation is exactly the supplied saved grid and source cache. -/
theorem original_eq (fibres : Fibres saved requested) : fibres.original = saved := fibres.1.property

/-- Read the identical cached matching at one original native vertex position. -/
@[expose] def get (fibres : Fibres saved requested) (index : Fin saved.sources.keys.length) :
    Fibre saved index requested := fibres.2.get index

/-- The cached native vertex point is the source of the same original signed occurrence. -/
theorem start_point (fibres : Fibres saved requested) (index : Fin saved.sources.keys.length) :
    (fibres.get index).1.val =
      (saved.occurrences.get (Fin.cast saved.sources.positions_length.symm index)).key.1 :=
  (fibres.get index).1.property.1

/-- The next matching's retained point is the same actual target of the current signed occurrence.

The original bounded cyclic key incidence supplies this scalar transport,
including the final-to-first join. The next source and previous target
therefore read the identical matching entry, without root reconstruction
or a supplied program-equivalence premise.
-/
theorem finish_point (fibres : Fibres saved requested) (index : Fin saved.sources.keys.length) :
    (fibres.get (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index)).1.val =
      (saved.occurrences.get (Fin.cast saved.sources.positions_length.symm index)).key.2 :=
  (fibres.start_point (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index)).trans
    (saved.occurrences.cyclic_key index).symm

end Fibres

end BoundaryGrid

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
