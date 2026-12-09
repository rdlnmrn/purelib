module

public import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Grid.Classification
import Purelib.Curves.Superelliptic.Branches.Punctures
public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid
public import Purelib.Polynomial.Geometry.Grid.ClearGridCoverage
public import Purelib.Riemann.Paths.PreparedPathWinding
import Purelib.Polynomial.Clearance.Box.Boundary.RootRadius
import Purelib.Polynomial.Winding.Box.Global
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Geometry.Grid.FromStates
import Purelib.RootIsolation.Grid.Branch.Location
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Dependent
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Dense.Gaussian

/-!
# Enclosing affine grids with interior original branch holes

The retained branch states supply an enclosing clear-line grid through the
shared framed extension. Each original branch is located inside its same
stored state and retained inverse source. Removed cells are therefore
strictly interior to the ambient frame, whose boundary has winding equal
to the original polynomial degree. No branch isolation is repeated.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Grid.Branch
open Purelib.Geometry.Rational
open Purelib.Polynomial.Geometry.Grid

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

/-- Enumerate the same stored branch states in their original finite branch order. -/
@[expose] def retainedStates (bank : BranchGrid neighborhoods higher) := List.ofFn bank.state

/-- Each original stored branch state occurs in the same retained state spine. -/
theorem state_mem_retainedStates (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    bank.state index ∈ bank.retainedStates := Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩

/-- Locate one original stored branch state in the same retained framed extension and shared numeric budget. -/
def framedLocation (bank : BranchGrid neighborhoods higher)
    (extension : FramedClearGrid.FramedExtension bank.grid bank.retainedStates)
    (budget : Location.BranchBudget extension.grid) (index : Fin curve.polynomial.natDegree) :
    Location.BranchLocation extension.grid (bank.state index) :=
  let member := bank.state_mem_retainedStates index
  let horizontal := FromStates.ofStates_x_bounds bank.retainedStates member
  let vertical := FromStates.ofStates_y_bounds bank.retainedStates member
  Location.BranchLocation.acquire budget (Nat.lt_trans (by decide : 0 < 1) higher)
    (neighborhoods.track higher index) (bank.state index)
    (extension.statesIncluded.vertical _ horizontal.1) (extension.statesIncluded.vertical _ horizontal.2)
    (extension.statesIncluded.horizontal _ vertical.1) (extension.statesIncluded.horizontal _ vertical.2)

set_option genInjectivity false in
/-- A framed refinement retaining the original branch bank and strictly smaller removed cells.

The original bank remains the index. The refined bank keeps the same
curve, inverse sources and branch labels, includes every original grid
coordinate and retains a boundary frame on its actual grid. Each selected
cell refines that branch's same original stored winding state.
-/
structure Framed (original : BranchGrid neighborhoods higher) : Type 1 where
  /-- The retained refined branch bank on the enclosing grid. -/
  bank : BranchGrid neighborhoods higher
  /-- The framed bank retains the SAME actual ambient Box as its original bank. -/
  ambient_eq : bank.ambient = original.ambient
  /-- Every original grid coordinate remains in the actual refined grid. -/
  included : Extension.CoordinateInclusion original.grid bank.grid
  /-- The ambient boundary frame on the actual refined grid. -/
  frame : FramedClearGrid.AmbientFrame bank.grid
  /-- Every selected cell refines its same original stored branch state. -/
  cell_refines_state : ∀ index, (bank.cell index).box.Refines (original.state index).box

constructive_injectivity Framed

namespace Framed

variable {original : BranchGrid neighborhoods higher}

/-- Construct a framed refinement from one retained grid extension and one common location budget.

The materialized location bank uses the original shrinking branch tracks.
Source widening keeps each newly located state and cell while composing
its certificate back to the same retained original inverse source.
-/
def ofExtension (original : BranchGrid neighborhoods higher)
    (extension : FramedClearGrid.FramedExtension original.grid original.retainedStates)
    (budget : Location.BranchBudget extension.grid) : Framed original :=
  let locations := Data.Vector.DependentVector.ofFn fun index =>
    (original.framedLocation extension budget index).widenSource (neighborhoods.source higher index)
      (original.location index).refines
  { bank := ⟨original.radius, original.radius_ge, original.ambient, original.ambient_eq,
      extension.grid, original.baseIncluded.trans extension.originalIncluded, budget, locations⟩
    ambient_eq := rfl
    included := extension.originalIncluded
    frame := extension.frame
    cell_refines_state := fun index => by
      change (locations.get index).cell.box.Refines (original.state index).box
      rw [Data.Vector.DependentVector.ofFn_get]
      exact (original.framedLocation extension budget index).cell_refines }

/-- Construct the original symmetric-boundary clearance on the supplied actual retained Box value. -/
private def symmetricClearance
    (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (degreePositive : 0 < polynomial.natDegree) (radius : Rat.Fraction.Rational)
    (radiusGe : Bounds.RootRadius.denseLargeSquareRadius polynomial ≤ radius)
    (ambient : Box) (ambientEq : ambient = Box.symmetric radius
      ((Bounds.RootRadius.denseLargeSquareRadius_pos polynomial).trans_le radiusGe).le) :
    Clearance.Box.Boundary.Basic.BoundaryClearance polynomial ambient :=
  Eq.mp (congrArg (fun box => Clearance.Box.Boundary.Basic.BoundaryClearance polynomial box) ambientEq.symm)
    (Clearance.Box.Boundary.RootRadius.symmetric_boundaryClearance degreePositive radiusGe)

/-- Frame the actual grid by the original root-square branch or by genuine larger-ambient state-side extension.

The radius, ambient, grid and state list are actual values. Equality with
the original coefficient radius selects the original boundary clearance and
unchanged FramedExtension.build algorithm. Only a genuinely enlarged radius
uses the exterior allowance; the dispatch is made once before state maps
and location callbacks.
-/
private def frameExtension
    (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (degreePositive : 0 < polynomial.natDegree) (radius : Rat.Fraction.Rational)
    (radiusGe : Bounds.RootRadius.denseLargeSquareRadius polynomial ≤ radius)
    (ambient : Box) (ambientEq : ambient = Box.symmetric radius
      ((Bounds.RootRadius.denseLargeSquareRadius_pos polynomial).trans_le radiusGe).le)
    (grid : ClearGrid polynomial ambient)
    (states : List (RootIsolation.State.WindingOne.Basic.WindingOneState polynomial
      (Bounds.RootRadius.Box.largeSquareBox polynomial))) :
    FramedClearGrid.FramedExtension grid states :=
  if same : radius = Bounds.RootRadius.denseLargeSquareRadius polynomial then
    have rootEq : ambient = Bounds.RootRadius.Box.largeSquareBox polynomial := by
      apply Box.ext
      · exact (congrArg Box.xLower ambientEq).trans (congrArg (fun value : Rat.Fraction.Rational => -value) same)
      · exact (congrArg Box.xUpper ambientEq).trans same
      · exact (congrArg Box.yLower ambientEq).trans (congrArg (fun value : Rat.Fraction.Rational => -value) same)
      · exact (congrArg Box.yUpper ambientEq).trans same
    let originalClearance := Clearance.Box.Boundary.RootRadius.largeSquare_boundaryClearance degreePositive
    let clearance : Clearance.Box.Boundary.Basic.BoundaryClearance polynomial ambient :=
      Eq.mp (congrArg (fun box => Clearance.Box.Boundary.Basic.BoundaryClearance polynomial box) rootEq.symm)
        originalClearance
    let build := fun actualStates : List (State.WindingOne.Basic.WindingOneState polynomial ambient) =>
      FramedClearGrid.FramedExtension.build grid clearance actualStates
    let construct := Eq.ndrec
      (motive := fun sourceAmbient =>
        ∀ actualStates : List (State.WindingOne.Basic.WindingOneState polynomial sourceAmbient),
          FramedClearGrid.FramedExtension grid actualStates) build rootEq
    construct states
  else
    let clearance := symmetricClearance polynomial degreePositive radius radiusGe ambient ambientEq
    FramedClearGrid.FramedExtension.ofRootStates polynomial degreePositive ambient grid
      (by
        have reflected := Rat.Fraction.Order.Arithmetic.neg_le_neg_direct radiusGe
        have included : (Bounds.RootRadius.Box.largeSquareBox polynomial).Refines
            (Box.symmetric radius
              ((Bounds.RootRadius.denseLargeSquareRadius_pos polynomial).trans_le radiusGe).le) :=
          ⟨reflected, radiusGe, reflected, radiusGe⟩
        exact Eq.mpr (congrArg
          (fun box => (Bounds.RootRadius.Box.largeSquareBox polynomial).Refines box) ambientEq) included)
      clearance states

/-- Enclose the original bank with the same ambient boundary and retain all refined branch locations once.

The original polynomial supplies the boundary clearance. One framed grid
extension and its common numeric budget are computed before the dependent
location bank, which reads the same retained original branch states.
-/
def ofBank (original : BranchGrid neighborhoods higher) : Framed original :=
  let extension := frameExtension curve.polynomial (Nat.lt_trans (by decide : 0 < 1) higher)
    original.radius original.radius_ge original.ambient original.ambient_eq original.grid original.retainedStates
  ofExtension original extension (Location.BranchBudget.ofGrid extension.grid)

/-- Materialized winding states refining the same original bank's retained source occurrences. -/
@[expose] def Sources (original : BranchGrid neighborhoods higher) : Type 1 :=
  Data.Vector.DependentVector fun index : Fin curve.polynomial.natDegree =>
    { state : State.WindingOne.Basic.WindingOneState curve.polynomial
        (Bounds.RootRadius.Box.largeSquareBox curve.polynomial) //
      state.box.Refines (original.state index).box }

/-- Enclose supplied source refinements while retaining the original branch bank and every old grid coordinate.

The supplied states are already materialized. Their side lines extend the
original grid once, and one shared location budget constructs its new
stored locations. Each actual selected cell refines the corresponding
supplied state; source widening preserves the original inverse owners.
-/
def ofSources (original : BranchGrid neighborhoods higher) (sources : Sources original) :
    { framed : Framed original // ∀ index, (framed.bank.cell index).box.Refines (sources.get index).val.box } := by
  let spine := List.ofFn fun index => (sources.get index).val
  let extension := frameExtension curve.polynomial (Nat.lt_trans (by decide : 0 < 1) higher)
    original.radius original.radius_ge original.ambient original.ambient_eq original.grid spine
  let budget := Location.BranchBudget.ofGrid extension.grid
  let located := fun index =>
    let member : (sources.get index).val ∈ spine := Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
    let horizontal := FromStates.ofStates_x_bounds spine member
    let vertical := FromStates.ofStates_y_bounds spine member
    Location.BranchLocation.acquire budget (Nat.lt_trans (by decide : 0 < 1) higher)
      (neighborhoods.track higher index) (sources.get index).val
      (extension.statesIncluded.vertical _ horizontal.1) (extension.statesIncluded.vertical _ horizontal.2)
      (extension.statesIncluded.horizontal _ vertical.1) (extension.statesIncluded.horizontal _ vertical.2)
  let locations := Data.Vector.DependentVector.ofFn fun index =>
    (located index).widenSource (neighborhoods.source higher index)
      ((sources.get index).property.trans (original.location index).refines)
  let framed : Framed original :=
    { bank := ⟨original.radius, original.radius_ge, original.ambient, original.ambient_eq,
      extension.grid, original.baseIncluded.trans extension.originalIncluded, budget, locations⟩
      ambient_eq := rfl
      included := extension.originalIncluded
      frame := extension.frame
      cell_refines_state := by
        intro index
        change (locations.get index).cell.box.Refines (original.state index).box
        rw [Data.Vector.DependentVector.ofFn_get]
        exact (located index).cell_refines.trans (sources.get index).property }
  refine ⟨framed, ?_⟩
  intro index
  change (locations.get index).cell.box.Refines (sources.get index).val.box
  rw [Data.Vector.DependentVector.ofFn_get]
  exact (located index).cell_refines

/-- A framed refinement retains its original bank's same numerical radius. -/
theorem radius_eq (framed : Framed original) : framed.bank.radius = original.radius :=
  (congrArg Box.xUpper framed.bank.ambient_eq).symm.trans
    ((congrArg Box.xUpper framed.ambient_eq).trans (congrArg Box.xUpper original.ambient_eq))

/-- Every refined branch hole lies strictly inside the same original ambient frame. -/
theorem hole_interior (framed : Framed original) (index : Fin curve.polynomial.natDegree) :
    (framed.bank.cell index).box.StrictInterior framed.bank.ambient := by
  have inside : (framed.bank.cell index).box.StrictInterior original.ambient :=
    Box.Refinement.StrictInterior.of_refines
      (Box.Refinement.StrictInterior.Boxes.trans_refines
        (original.state_strict_cell index) (original.cell index).box_refines) (framed.cell_refines_state index)
  exact Eq.mpr (congrArg (fun box => (framed.bank.cell index).box.StrictInterior box) framed.ambient_eq) inside

/-- Read the actual enclosing boundary walk on the retained framed grid. -/
@[expose] def exterior (framed : Framed original) := framed.frame.boundary

/-- The actual enclosing boundary has raw polynomial winding four times the original degree. -/
theorem exterior_winding (framed : Framed original) :
    Riemann.Paths.PreparedPathWinding.ClearPath.rawWinding framed.exterior.path =
      (4 : Int) * curve.polynomial.natDegree :=
  framed.frame.boundary_winding.trans
    ((congrArg (Winding.Box.Basic.quadrupledBoxWinding curve.polynomial) framed.bank.ambient_eq).trans
      (Winding.Box.Global.quadrupledBoxWinding_symmetric_eq_degree
        (Nat.lt_trans (by decide : 0 < 1) higher) framed.bank.radius_ge))

/-- Locate every rational point of the complete ambient box in an actual retained framed-grid cell. -/
def locate (framed : Framed original) (point : Gaussian.Basic.Canonical)
    (inside : framed.bank.ambient.Contains point) :
    ClearGridCoverage.Located framed.bank.grid point :=
  framed.frame.locate framed.bank.ambient_proper point inside

/-- Prepare the exact ordinary-face and branch-hole caches of this retained enclosing bank. -/
def punctures (framed : Framed original) : PuncturedFaces framed.bank := PuncturedFaces.ofBank framed.bank

/-- Every removed face in the exact enclosing partition is a genuine interior branch hole. -/
theorem puncture_interior (framed : Framed original) (hole : BranchHole framed.bank) :
    hole.cell.box.StrictInterior framed.bank.ambient := by
  rw [hole.cell_eq]
  exact framed.hole_interior hole.index

/-- Construct all original branch holes' ordinary-neighbor rows from the retained enclosing frame.

The same framing certificate supplies every required strict interior bound.
The procedure retains the supplied punctured-face cache and performs only
geometric neighbor lookup and classification in that existing cache.
-/
def holeNeighbors (framed : Framed original) (faces : PuncturedFaces framed.bank) : faces.HoleNeighborBank :=
  PuncturedFaces.HoleNeighborBank.ofFaces faces framed.frame fun hole =>
    framed.puncture_interior (faces.holes[hole.val]'hole.isLt)

end Framed

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
