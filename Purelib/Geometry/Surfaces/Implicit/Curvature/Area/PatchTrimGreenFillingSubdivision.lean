module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimGreenFilling
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideSewingSubdivision
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Quantitative transfers through exact common kept-leaf face cuts -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.AreaReading

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (sum_permutation)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Fraction.Rational 3} {ambient : Box} {normal : Fin 3}
  {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient}
  {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat} {mesh : Mesh patch.parameterBox}

/-- Split the actual kept faces at the common physical cuts before matching coarse and fine neighbours. -/
public def greenSubdivision (saved : AreaReading patch trim jet grid depth mesh) :
    FillingSide.SewnSubdivision saved.greenSides :=
  FillingSide.subdivideAndSew saved.greenSides

/-- The actual refined exterior endpoints remain in the same original graph chart. -/
public theorem subdividedExterior_inside (saved : AreaReading patch trim jet grid depth mesh)
    (sewing : FillingSide.SewnSubdivision saved.greenSides) {edge : Canonical × Canonical}
    (member : edge ∈ sewing.exterior) :
    patch.parameterBox.Contains edge.1 ∧ patch.parameterBox.Contains edge.2 := by
  obtain ⟨side, found, same⟩ := Map.mem_map.mp member
  obtain ⟨original, present, owner⟩ := sewing.exposed_owner found
  have inside : side.1.Refines patch.parameterBox := owner.symm ▸ saved.greenSide_boxRefines present
  rw [← same]
  exact ⟨inside.contains side.2.endpoints_inside.1, inside.contains side.2.endpoints_inside.2⟩

/-- Check each exterior mark against the actual refined directed occurrences, including multiplicity. -/
public def certifySubdividedExterior (saved : AreaReading patch trim jet grid depth mesh)
    (sewing : FillingSide.SewnSubdivision saved.greenSides) (marked : List (Canonical × Canonical)) :
    Except (Permutation.Invalid sewing.exterior marked) (Permutation.Certificate sewing.exterior marked) :=
  Permutation.certify sewing.exterior marked

/-- The signed original masked area and marked refined boundary have three separate finite allowances.

The source kept-cell Green estimates are unchanged. Their coarse side
readings compare to the exact same-line subedges through the actual
per-source subdivision fee. The original mixed-area omission is paid
independently of the edge comparison.
-/
public theorem value_add_subdividedGreen_le (saved : AreaReading patch trim jet grid depth mesh)
    (sewing : FillingSide.SewnSubdivision saved.greenSides) {marked : List (Canonical × Canonical)}
    (common : Permutation.Certificate sewing.exterior marked) :
    Fraction.abs (saved.value + (marked.map (liftedChord patch first grid depth)).sum) ≤
      saved.omissionBound + (saved.greenAllowance + sewing.endpointAllowance (liftedChord patch first grid depth)) := by
  let read := liftedChord patch first grid depth
  let coarse := (saved.greenSides.map fun side => read side.2.endpoints).sum
  let fine := (sewing.exterior.map read).sum
  let inside := saved.interior AreaLeaf.value
  rw [← sum_permutation read common.permutation]
  change Fraction.abs (saved.value + fine) ≤ _
  rw [show saved.value + fine = (saved.value - inside) + ((inside + coarse) + -(coarse - fine)) by ring1]
  have motion := sewing.endpointSum_sub_exterior_le read (liftedChord_swap patch first grid depth)
  have negative : Fraction.abs (-(coarse - fine)) ≤ sewing.endpointAllowance read :=
    (abs_neg_direct _).trans_le motion
  exact (abs_add_le_direct _ _).trans (Fraction.Order.Arithmetic.add_le_add_direct saved.value_sub_interior_le
    ((abs_add_le_direct _ _).trans (Fraction.Order.Arithmetic.add_le_add_direct
      saved.interior_add_greenSides_le negative)))

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.AreaReading
