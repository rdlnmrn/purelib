module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
public import Purelib.Roots.Power.MeshCoords.InverseModel.Leaf
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-!
# Full saved-row primitive banks on retained whole-leaf Models

The actual model bank is complete before incident tolerances are paid.
Their retained common maximum is a value before one original
complete mixed polynomial and DensePrimitive are materialized per entry.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {baseBudget fineBudget : Region.Budget cell clearance degree} {mesh : Mesh fineBudget}
  {coordinates : Coordinates mesh} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {box : Box} {lower upper : Fraction.Rational}
  {source : InverseSource baseBudget savedPolynomial box lower upper}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {paid : InverseSource.InverseRadius source constants ceiling} {current start : Nat}

/-- The same complete original primitive bank indexed by the actual retained Models.

Each entry is the original BoundaryPrimitive at the SAME saved query and
preparation. This exact type view retains all row, sheet and refinement
indices without adding a cache, model or alternate primitive family.
-/
@[expose] def LeafPrimitives (rows : curve.RowPolynomials coefficients)
    (models : Coordinates.QueryAt.LeafModels coordinates paid current start)
    (index : Nat) : Type 2 :=
  DependentVector fun row : Fin coordinates.count =>
    DependentVector fun sheet : Fin degree.value =>
      rows.BoundaryPrimitive (degree := degree) (DegreeShape := DegreeShape) (curve := curve)
        (coefficients := coefficients) (baseAmbient := baseAmbient) (cell := cell) (clearance := clearance)
        (budget := fineBudget) (mesh := mesh) (coordinates := coordinates)
        (position := (row, sheet, (0 : Fin 2))) (outer := 0) (inner := 0)
        (outerUnit := ⟨by decide, by decide⟩) (innerUnit := ⟨by decide, by decide⟩)
        (query := ((models.get row).get sheet).1) (current := current) (start := start)
        ((models.get row).get sheet).2.val index

/-- Prepare the original full-row primitive from one complete saved leaf and sheet entry.

The supplied pair is the original retained query and boundary preparation.
Every nominal owner is an explicit value argument, and both projections
feed the unchanged original boundary-primitive producer exactly once.
-/
@[expose] def prepareSavedPrimitive
    (degree : Nat.Positive.RootDegree) {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
    {baseBudget : Region.Budget cell clearance degree}
    (fineBudget : Region.Budget cell clearance degree) (mesh : Mesh fineBudget)
    (coordinates : Coordinates mesh) {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {box : Box} {lower upper : Fraction.Rational}
    {source : InverseSource baseBudget savedPolynomial box lower upper}
    {constants : InverseRootComparison.Power.MismatchConstants degree}
    {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
    (paid : InverseSource.InverseRadius source constants ceiling) (current start : Nat)
    (rows : curve.RowPolynomials coefficients) (row : Fin coordinates.count) (sheet : Fin degree.value)
    (entry :
      (query : Coordinates.QueryAt fineBudget mesh coordinates (row, sheet, (0 : Fin 2)) 0 0
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩) ×
        {retained : Coordinates.QueryAt.BoundaryPreparation query current start //
          paid.radius ≤ retained.radius})
    (index : Nat) : rows.BoundaryPrimitive entry.2.val index :=
  rows.prepareBoundaryPrimitive (degree := degree) (DegreeShape := DegreeShape) (curve := curve)
    (coefficients := coefficients) (baseAmbient := baseAmbient) (cell := cell) (clearance := clearance)
    (budget := fineBudget) (mesh := mesh) (coordinates := coordinates)
    (position := (row, sheet, (0 : Fin 2))) (outer := 0) (inner := 0)
    (outerUnit := ⟨by decide, by decide⟩) (innerUnit := ⟨by decide, by decide⟩)
    (query := entry.1) (current := current) (start := start) entry.2.val index

/-- Retain one original full mixed polynomial and DensePrimitive at every already saved whole-leaf Model.

The actual numerical maximum is paid before this constructor. Both
original dependent-vector spines are consumed structurally. Every saved
query, preparation, coefficient row and reciprocal power stays in its
original family; no count, query or Model is reconstructed.
-/
@[expose] def prepareLeafPrimitives (rows : curve.RowPolynomials coefficients)
    (models : Coordinates.QueryAt.LeafModels coordinates paid current start)
    (index : Nat) :
    LeafPrimitives rows models index :=
  models.map fun row saved saved_eq =>
    let prepared : DependentVector (fun sheet : Fin degree.value =>
        rows.BoundaryPrimitive (saved.get sheet).2.val index) :=
      saved.map fun sheet entry entry_eq =>
        let primitive :=
          prepareSavedPrimitive (DegreeShape := DegreeShape) (curve := curve) (coefficients := coefficients)
            (baseAmbient := baseAmbient) (cell := cell) (clearance := clearance) (baseBudget := baseBudget)
            (savedPolynomial := savedPolynomial) (box := box) (lower := lower) (upper := upper)
            (source := source) (constants := constants) (ceiling := ceiling)
            degree fineBudget mesh coordinates paid current start rows row sheet entry index
        have sameType : rows.BoundaryPrimitive entry.2.val index =
            rows.BoundaryPrimitive (saved.get sheet).2.val index := by
          cases entry_eq
          rfl
        Eq.mp sameType primitive
    have sameType :
        DependentVector (fun sheet : Fin degree.value => rows.BoundaryPrimitive (saved.get sheet).2.val index) =
        DependentVector (fun sheet : Fin degree.value =>
          rows.BoundaryPrimitive ((models.get row).get sheet).2.val index) := by
      cases saved_eq
      rfl
    Eq.mp sameType prepared

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
