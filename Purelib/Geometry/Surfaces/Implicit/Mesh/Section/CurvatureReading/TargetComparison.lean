module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetAtlas
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetClippingPreparation
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Atlas
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Request
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Vertex
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Compare original and inverse curvature at their exact shared atlas atom indices -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open GaussMap.Census.Named (AtlasGrid)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right sumFin_sub sumFin_swap)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (OverlapEntry)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureReading prepared spatialDepth extraDepth quarter}
variable {depth vertexDepth : Nat} {target : Box}

/-- Read a rational observation of the actual crossing at one retained original mesh vertex. -/
public def meshVertexSample (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (extra : Nat) (vertex : Fin (MeshProposal.ofSource prepared.flat.source).vertexCount) : Vector3 Rational :=
  prepared.sampleMeshVertex original.mesh extra vertex

/-- The cached ambient-edge sampler reproduces the original full lifted crossing reading at every depth. -/
public theorem meshVertexSample_eq_crossingSample (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (extra : Nat) (vertex : Fin (MeshProposal.ofSource prepared.flat.source).vertexCount) :
    let lifted := (prepared.liftMeshVertex original.mesh vertex).2.val
    let saved := lifted.crossingSample (lifted.interiorDepth + extra)
    original.meshVertexSample extra vertex = ⟨saved.point 0, saved.point 1, saved.point 2⟩ := by
  let lifted := (prepared.liftMeshVertex original.mesh vertex).2.val
  let saved := lifted.crossingSample (lifted.interiorDepth + extra)
  unfold meshVertexSample
  exact (prepared.sampleMeshVertex_eq original.mesh extra vertex).trans
    (Vector3.ext (saved.sample_eq 0) (saved.sample_eq 1) (saved.sample_eq 2)).symm

/-- The atlas uses the same retained refined rational sample at each original mesh vertex. -/
public abbrev AtlasVertices (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (extra : Nat) :=
  {points : VectorData (Vector3 Rational) (MeshProposal.ofSource prepared.flat.source).vertexCount //
    ∀ vertex, points vertex = original.meshVertexSample extra vertex}

namespace AtlasVertices

/-- The head position of a nonempty retained suffix is inside the original bank. -/
private theorem headBound {offset remaining count : Nat} (bounded : offset + (remaining + 1) ≤ count) :
    offset < count :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos remaining)) bounded

/-- Advancing past the actual head leaves the same suffix endpoint. -/
private theorem tailBound {offset remaining count : Nat} (bounded : offset + (remaining + 1) ≤ count) :
    offset + 1 + remaining ≤ count := by
  rw [Nat.add_assoc, Nat.add_comm 1 remaining]
  exact bounded

/-- Materialize the indexed vertex reads by traversing the original retained bank spine. -/
private def buildSuffix {Kind Entry : Type} {count : Nat} (read : Fin count → Entry) :
    {remaining : Nat} → VectorData Kind remaining → (offset : Nat) →
      offset + remaining ≤ count → VectorData Entry remaining
  | _, .nil, _, _ => .nil
  | _, .cons _ tail, offset, bounded =>
      .cons (read ⟨offset, headBound bounded⟩) (buildSuffix read tail (offset + 1) (tailBound bounded))

/-- A suffix read uses the actual bounded original index, with no reordering. -/
private theorem buildSuffix_apply {Kind Entry : Type} {count : Nat} (read : Fin count → Entry) :
    {remaining : Nat} → (shape : VectorData Kind remaining) → (offset : Nat) →
      (bounded : offset + remaining ≤ count) → (index : Fin remaining) →
      buildSuffix read shape offset bounded index =
        read ⟨offset + index.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left index.isLt offset) bounded⟩
  | _, .nil, _, _, index => Fin.elim0 index
  | _, .cons _ _, offset, bounded, ⟨0, _⟩ => by
      apply congrArg read
      exact Fin.ext (Nat.add_zero offset).symm
  | _, .cons _ tail, offset, bounded, ⟨index + 1, inside⟩ => by
      let inner := (⟨index, Nat.lt_of_succ_lt_succ inside⟩ : Fin _)
      refine (buildSuffix_apply read tail (offset + 1) (tailBound bounded) inner).trans (congrArg read ?_)
      apply Fin.ext
      change offset + 1 + index = offset + (index + 1)
      rw [Nat.add_assoc, Nat.add_comm 1 index]

/-- Cache each original crossing observation by visiting the already assembled mesh link orders. -/
public def build (original : CurvatureReading prepared spatialDepth extraDepth quarter) (extra : Nat) :
    AtlasVertices original extra := by
  let orders := original.mesh.orders
  let read := original.meshVertexSample extra
  have same : 0 + (MeshProposal.ofSource prepared.flat.source).vertexCount ≤
      (MeshProposal.ofSource prepared.flat.source).vertexCount := by rw [Nat.zero_add]
  refine ⟨buildSuffix read orders 0 same, fun vertex => (buildSuffix_apply read orders 0 same vertex).trans ?_⟩
  exact congrArg read (Fin.ext (Nat.zero_add _))

end AtlasVertices

/-- The inverse atlas uses the original polynomial partition, incidence, and original vertex samples. -/
public abbrev InverseAtlas (samples : AtlasVertices original vertexDepth) (depth : Nat) (target : Box) :=
  AtlasGrid equation input.partition original.mesh.orders (fun vertex => samples.val vertex) depth target

/-- The sum of source omission, atom comparison, and inverse Euler allowances. -/
public def atlasTransportAllowance (samples : AtlasVertices original vertexDepth)
    (source : AtlasTargetBank original (cells (depth + 1) target)) (inverse : InverseAtlas samples depth target)
    (rate : Fin 3 → Fin (cells (depth + 1) target).length → Rational) : Rational :=
  source.edited.residual.magnitude + (sumFin fun axis => sumFin (rate axis)) + inverse.allowance quarter

/-- Local signed transport on the actual atlas atoms bounds the whole original reading against its own Euler count.

The comparison keeps the original source omission, both signed finite
atom readings, and the inverse atlas normalization. Its hypotheses are
indexed by the same exact axis and rectangle in both banks.
-/
public theorem abs_sub_euler_le_of_atomTransport (samples : AtlasVertices original vertexDepth)
    (source : AtlasTargetBank original (cells (depth + 1) target)) (inverse : InverseAtlas samples depth target)
    (rate : Fin 3 → Fin (cells (depth + 1) target).length → Rational)
    (transport : ∀ axis index,
      Fraction.abs (source.atom axis index - inverse.atom axis index quarter) ≤ rate axis index)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) :
    Fraction.abs (original.value - (original.mesh.euler : Rational)) ≤
      atlasTransportAllowance samples source inverse rate := by
  let active := sumFin (fun axis => sumFin (source.atom axis))
  let folded := inverse.source quarter
  let euler : Rational := original.mesh.euler
  let sourceAxis := fun axis => sumFin (source.atom axis)
  let inverseAxis := fun axis => sumFin (fun index => inverse.atom axis index quarter)
  let difference := fun axis index => source.atom axis index - inverse.atom axis index quarter
  have atomEq : active - folded = sumFin (fun axis => sumFin (difference axis)) := by
    unfold active folded
    rw [inverse.source_eq_sum_atoms]
    change sumFin sourceAxis - sumFin inverseAxis = _
    rw [← sumFin_sub]
    exact sumFin_congr (fun axis => (sumFin_sub (source.atom axis) (fun index => inverse.atom axis index quarter)).symm)
  have atomError : Fraction.abs (active - folded) ≤ sumFin (fun axis => sumFin (rate axis)) := by
    rw [atomEq]
    exact (abs_sumFin_le _).trans (sumFin_le (fun axis =>
      (abs_sumFin_le _).trans (sumFin_le (transport axis))))
  have inverseError : Fraction.abs (folded - euler) ≤ inverse.allowance quarter := by
    change Fraction.abs (inverse.source quarter - (original.mesh.euler : Rational)) ≤ _
    rw [original.mesh.euler_eq_owner]
    exact inverse.abs_sub_euler_le original.mesh.manifold quarter left right bottom top
  have sumError := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct source.abs_residual_le atomError) inverseError
  have split : original.value - euler =
      ((original.value - active) + (active - folded)) + (folded - euler) := by ring1
  rw [split]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct (Bounds.Abs.abs_add_le_direct _ _) (le_refl _)).trans sumError)

/-- Compare the same original and inverse contributions one named ambient leaf at a time.

Each original face contributes to its actual ambient leaf. The inverse
atom sums the corresponding rotated enumeration of those same leaves.
-/
public theorem abs_sub_euler_le_of_leafTransport (samples : AtlasVertices original vertexDepth)
    (source : AtlasTargetBank original (cells (depth + 1) target)) (inverse : InverseAtlas samples depth target)
    (rate : Fin 3 → Fin (cells (depth + 1) target).length → Fin input.partition.leaves.length → Rational)
    (transport : ∀ axis index leaf,
      Fraction.abs (source.leafAtom axis index leaf - inverse.leafAtom axis index leaf quarter) ≤ rate axis index leaf)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) :
    Fraction.abs (original.value - (original.mesh.euler : Rational)) ≤
      atlasTransportAllowance samples source inverse (fun axis index => sumFin (rate axis index)) := by
  apply abs_sub_euler_le_of_atomTransport samples source inverse _ _ left right bottom top
  intro axis index
  rw [source.atom_eq_sum_leaves, inverse.atom_eq_sum_leaves, ← sumFin_sub]
  exact (abs_sumFin_le _).trans (sumFin_le (transport axis index))

/-- If the actual transport allowance pays the squared request, the original reading attains that request. -/
public theorem squared_sub_euler_lt_of_atomTransport (samples : AtlasVertices original vertexDepth)
    (source : AtlasTargetBank original (cells (depth + 1) target)) (inverse : InverseAtlas samples depth target)
    (rate : Fin 3 → Fin (cells (depth + 1) target).length → Rational)
    (transport : ∀ axis index,
      Fraction.abs (source.atom axis index - inverse.atom axis index quarter) ≤ rate axis index)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) (request : Request)
    (paid : (atlasTransportAllowance samples source inverse rate) ^ 2 < request.targetSq) :
    (original.value - (original.mesh.euler : Rational)) ^ 2 < request.targetSq := by
  have bound := abs_sub_euler_le_of_atomTransport samples source inverse rate transport left right bottom top
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) bound 2
  rw [Bounds.Abs.abs_sq_direct] at squared
  exact squared.trans_lt paid

namespace AtlasClipping

variable {cornerDepth : Nat} {rows : List (ProjectedRow original cornerDepth)}

/-- The actual signed clipped contributions to one target atom, in full-turn units. -/
public def fullTurnAtom (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) : Rational :=
  bank.atom axis index / quarter.fullTurnDenominator

/-- Normalize the exact signed atom by the original full-turn denominator. -/
public theorem fullTurnAtom_eq (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) :
    bank.fullTurnAtom axis index = bank.atom axis index / quarter.fullTurnDenominator := (rfl)

/-- The complete signed clipped source reading in full-turn units. -/
public def fullTurnValue (bank : AtlasClipping rows target depth) : Rational :=
  sumFin (fun axis => sumFin (bank.atom axis)) / quarter.fullTurnDenominator

/-- Read the entire signed clipped contribution from the original retained root clips. -/
public def rootFullTurnValue (root : (i : Fin rows.length) → OverlapEntry (rows.get i).fan target) : Rational :=
  sumFin (fun i => (root i).2.val * (rows.get i).coefficient) / quarter.fullTurnDenominator

/-- Read the signed full-turn value from exactly the original cached root overlaps. -/
public theorem rootFullTurnValue_eq (root : (i : Fin rows.length) → OverlapEntry (rows.get i).fan target) :
    rootFullTurnValue root =
      (sumFin fun i => (root i).2.val * (rows.get i).coefficient) / quarter.fullTurnDenominator := (rfl)

/-- Summing the actual refined atoms agrees with reading the same root clips. -/
public theorem fullTurnValue_eq_root (bank : AtlasClipping rows target depth)
    (root : (i : Fin rows.length) → OverlapEntry (rows.get i).fan target) :
    bank.fullTurnValue = rootFullTurnValue root := by
  unfold fullTurnValue rootFullTurnValue
  apply congrArg (· / quarter.fullTurnDenominator)
  rw [sumFin_swap]
  exact ((sumFin_congr bank.sum_axes).trans (sumFin_swap _)).trans
    (sumFin_congr fun i => bank.row_root_term i (root i))

/-- Normalize at the original atlas atoms or once at the final sum with the same exact result. -/
public theorem fullTurnValue_eq_sum (bank : AtlasClipping rows target depth) :
    bank.fullTurnValue = sumFin (fun axis => sumFin (bank.fullTurnAtom axis)) := by
  unfold fullTurnValue fullTurnAtom
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  rw [← sumFin_mul_right]
  exact sumFin_congr (fun _ => (sumFin_mul_right _ _).symm)

/-- The same clipped reading at one original ambient leaf, in full-turn units. -/
public def fullTurnLeafAtom (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) : Rational :=
  bank.leafAtom axis index leaf / quarter.fullTurnDenominator

/-- The normalized leaf atom divides the same original signed weight by the original full-turn period. -/
public theorem fullTurnLeafAtom_eq (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    bank.fullTurnLeafAtom axis index leaf = bank.leafAtom axis index leaf / quarter.fullTurnDenominator := (rfl)

/-- The actual normalized clipped atom is the sum over its original ambient leaves. -/
public theorem fullTurnAtom_eq_sum_leaves (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) :
    bank.fullTurnAtom axis index = sumFin (fun leaf => bank.fullTurnLeafAtom axis index leaf) := by
  unfold fullTurnAtom fullTurnLeafAtom
  rw [bank.atom_eq_sum_leaves axis index]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  exact (sumFin_mul_right _ _).symm

/-- The full-turn source, count transport, and omitted target allowances for the original reading. -/
public def countTransportAllowance (samples : AtlasVertices original vertexDepth)
    (inverse : InverseAtlas samples depth target) (sourceAllowance : Rational)
    (rate : Fin 3 → Fin (cells (depth + 1) target).length → Fin input.partition.leaves.length → Rational) :
    Rational :=
  sourceAllowance + (sumFin fun axis => sumFin fun index => sumFin (rate axis index)) + inverse.countAllowance quarter

/-- Read the exact three allowances composing the original leafwise transport bound. -/
public theorem countTransportAllowance_eq (samples : AtlasVertices original vertexDepth)
    (inverse : InverseAtlas samples depth target) (sourceAllowance : Rational)
    (rate : Fin 3 → Fin (cells (depth + 1) target).length → Fin input.partition.leaves.length → Rational) :
    countTransportAllowance samples inverse sourceAllowance rate =
      sourceAllowance + (sumFin fun axis => sumFin fun index => sumFin (rate axis index)) +
        inverse.countAllowance quarter := (rfl)

/-- Pay the original Euler comparison from the signed difference of the two complete readings. -/
public theorem abs_sub_euler_le_of_countDifference (samples : AtlasVertices original vertexDepth)
    (source : AtlasClipping rows target depth) (inverse : InverseAtlas samples depth target)
    (sourceAllowance transportAllowance : Rational)
    (sourcePaid : Fraction.abs (original.value - source.fullTurnValue) ≤ sourceAllowance)
    (transport : Fraction.abs (source.fullTurnValue - inverse.countSource quarter) ≤ transportAllowance)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) :
    Fraction.abs (original.value - (original.mesh.euler : Rational)) ≤
      sourceAllowance + transportAllowance + inverse.countAllowance quarter := by
  let forward := source.fullTurnValue
  let counted := inverse.countSource quarter
  let euler : Rational := original.mesh.euler
  have countPaid : Fraction.abs (counted - euler) ≤ inverse.countAllowance quarter := by
    change Fraction.abs (inverse.countSource quarter - (original.mesh.euler : Rational)) ≤ _
    rw [original.mesh.euler_eq_owner]
    exact inverse.abs_countSource_sub_euler_le original.mesh.manifold quarter left right bottom top
  rw [show original.value - euler =
      ((original.value - forward) + (forward - counted)) + (counted - euler) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct ((Bounds.Abs.abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct sourcePaid transport)) countPaid)

/-- The signed difference between the full readings is bounded by the sum of the original leaf allowances. -/
public theorem abs_fullTurnValue_sub_countSource_le (samples : AtlasVertices original vertexDepth)
    (source : AtlasClipping rows target depth) (inverse : InverseAtlas samples depth target)
    (rate : Fin 3 → Fin (cells (depth + 1) target).length → Fin input.partition.leaves.length → Rational)
    (transport : ∀ axis index leaf,
      Fraction.abs (source.fullTurnLeafAtom axis index leaf - inverse.leafCountWeight axis index leaf quarter) ≤
        rate axis index leaf) :
    Fraction.abs (source.fullTurnValue - inverse.countSource quarter) ≤
      sumFin (fun axis => sumFin (fun index => sumFin (rate axis index))) := by
  rw [source.fullTurnValue_eq_sum, inverse.countSource_eq_sum_leafWeights, ← sumFin_sub]
  apply (abs_sumFin_le _).trans
  apply sumFin_le
  intro axis
  rw [← sumFin_sub]
  apply (abs_sumFin_le _).trans
  apply sumFin_le
  intro index
  rw [source.fullTurnAtom_eq_sum_leaves, ← sumFin_sub]
  exact (abs_sumFin_le _).trans (sumFin_le (transport axis index))

/-- Pay the curvature transport using forward clip errors against the actual named inverse counts.

The source allowance pays the change from the original smooth reading to
the projected and clipped sums. Each forward leaf error uses the exact
count and target weight of its retained inverse leaf.
-/
public theorem abs_sub_euler_le_of_countTransport (samples : AtlasVertices original vertexDepth)
    (source : AtlasClipping rows target depth) (inverse : InverseAtlas samples depth target)
    (sourceAllowance : Rational) (rate : Fin 3 → Fin (cells (depth + 1) target).length →
      Fin input.partition.leaves.length → Rational)
    (sourcePaid : Fraction.abs (original.value - source.fullTurnValue) ≤ sourceAllowance)
    (transport : ∀ axis index leaf,
      Fraction.abs (source.fullTurnLeafAtom axis index leaf - inverse.leafCountWeight axis index leaf quarter) ≤
        rate axis index leaf)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) :
    Fraction.abs (original.value - (original.mesh.euler : Rational)) ≤
      countTransportAllowance samples inverse sourceAllowance rate :=
  source.abs_sub_euler_le_of_countDifference samples inverse sourceAllowance _ sourcePaid
    (source.abs_fullTurnValue_sub_countSource_le samples inverse rate transport) left right bottom top

/-- Pay the original squared-error request using the actual signed count transport. -/
public theorem squared_sub_euler_lt_of_countTransport (samples : AtlasVertices original vertexDepth)
    (source : AtlasClipping rows target depth) (inverse : InverseAtlas samples depth target)
    (sourceAllowance : Rational) (rate : Fin 3 → Fin (cells (depth + 1) target).length →
      Fin input.partition.leaves.length → Rational)
    (sourcePaid : Fraction.abs (original.value - source.fullTurnValue) ≤ sourceAllowance)
    (transport : ∀ axis index leaf,
      Fraction.abs (source.fullTurnLeafAtom axis index leaf - inverse.leafCountWeight axis index leaf quarter) ≤
        rate axis index leaf)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) (request : Request)
    (paid : (countTransportAllowance samples inverse sourceAllowance rate) ^ 2 < request.targetSq) :
    (original.value - (original.mesh.euler : Rational)) ^ 2 < request.targetSq := by
  have bound := source.abs_sub_euler_le_of_countTransport samples inverse sourceAllowance rate
    sourcePaid transport left right bottom top
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) bound 2
  rw [Bounds.Abs.abs_sq_direct] at squared
  exact squared.trans_lt paid

end AtlasClipping

namespace ProjectionAttempts

variable {cornerDepth : Nat}

/-- Pay the change from the original observation to its complete root-clipped projected reading. -/
public theorem abs_value_sub_fullTurnValue_le
    (attempts : ProjectionAttempts original cornerDepth) (source : AtlasClipping attempts.rows target depth)
    (root : (i : Fin attempts.rows.length) → OverlapEntry (attempts.rows.get i).fan target)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth) :
    Fraction.abs (original.value - source.fullTurnValue) ≤
      (attempts.allowance + attempts.outsideAllowance root) / quarter.fullTurnDenominator :=
  attempts.abs_value_sub_atoms_le source root early late

/-- Apply signed count transport to the exact original projected preparation and root loss. -/
public theorem squared_sub_euler_lt_of_countTransport
    (attempts : ProjectionAttempts original cornerDepth) (samples : AtlasVertices original vertexDepth)
    (source : AtlasClipping attempts.rows target depth) (inverse : InverseAtlas samples depth target)
    (root : (i : Fin attempts.rows.length) → OverlapEntry (attempts.rows.get i).fan target)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth)
    (rate : Fin 3 → Fin (cells (depth + 1) target).length → Fin input.partition.leaves.length → Rational)
    (transport : ∀ axis index leaf,
      Fraction.abs (source.fullTurnLeafAtom axis index leaf - inverse.leafCountWeight axis index leaf quarter) ≤
        rate axis index leaf)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) (request : Request)
    (paid : (AtlasClipping.countTransportAllowance samples inverse
      ((attempts.allowance + attempts.outsideAllowance root) / quarter.fullTurnDenominator) rate) ^ 2 <
        request.targetSq) :
    (original.value - (original.mesh.euler : Rational)) ^ 2 < request.targetSq :=
  source.squared_sub_euler_lt_of_countTransport samples inverse _ rate
    (attempts.abs_value_sub_atoms_le source root early late) transport left right bottom top request paid

end ProjectionAttempts

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
