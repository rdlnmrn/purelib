module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.PatchEdgeSplit
public import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Boundary.BoundaryCaps
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
public import Purelib.Topology.Surface.Sewing.PrimitiveSewing
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Integration.Rectangular.RawEnergyTail
public import Purelib.Integration.Periods.ScalarTailLower
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.SynchronizedQuotient
public import Purelib.Integration.Periods.NamedMatrixActionBound

/-! # Pure dimension-`g` period package and decoupled wedge-validity predicates -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive (dyadicTriangleBoundaryWedge)
open Purelib.Curves.Hyperelliptic.Integration (RawEnergyTail)
open Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
  (MatrixEquivalent NamedMatrix ScaledInverseCertificate TailSynchronizedPreparation matrixMul normalize transpose)
open Purelib.Curves.Hyperelliptic.Readings.NamedMatrixActionBound (UniformActionBound)
open Purelib.Topology.Polygon.Stokes
  (OrientedEdge OrientedTriangle PrimitivePoint Triangulation triangleWedgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)

/-- Normalized period matrix `Ω = A⁻¹ B`, synchronized quotient and Riemann bilinear relations. -/
public structure PurePeriodsNormalized {g : Nat} (aMatrix bMatrix : NamedMatrix g)
    (scalarFloor : ScalarTailLowerCertificate aMatrix) where
  /-- The retained scaled inverse certificate on A. -/
  aInverse : ScaledInverseCertificate aMatrix
  /-- The retained normalized period matrix `Ω = A⁻¹ B`. -/
  omega : NamedMatrix g
  /-- Defining equation `Ω = A⁻¹ B`. -/
  omega_eq : omega = normalize aMatrix bMatrix aInverse
  /-- The synchronized tail quotient certifying strict positivity of `Im(Ω)`. -/
  synchronized : TailSynchronizedPreparation aMatrix bMatrix scalarFloor
  /-- First Riemann bilinear relation `A Bᵀ = B Aᵀ`. -/
  periodRelation : MatrixEquivalent (matrixMul aMatrix (transpose bMatrix))
    (matrixMul bMatrix (transpose aMatrix))
  /-- Symmetry `Ω = Ωᵀ` of the normalized period matrix. -/
  symmetry : MatrixEquivalent omega (transpose omega)

/-- Pure dimension-`g` period theorem package independent of curve-specific geometry binders. -/
public structure PurePeriods (g : Nat) where
  /-- The retained named A-period matrix. -/
  aMatrix : NamedMatrix g
  /-- The retained named B-period matrix. -/
  bMatrix : NamedMatrix g
  /-- The retained raw unnormalized A/B energy tail. -/
  rawEnergy : RawEnergyTail aMatrix bMatrix
  /-- The retained uniform action bound on A. -/
  aBound : UniformActionBound aMatrix
  /-- The retained uniform action bound on B. -/
  bBound : UniformActionBound bMatrix
  /-- The retained scalar tail lower certificate on det(A). -/
  scalarFloor : ScalarTailLowerCertificate aMatrix
  /-- The normalized period matrix `Ω = A⁻¹ B`, synchronized quotient and Riemann bilinear relations. -/
  normalized : PurePeriodsNormalized aMatrix bMatrix scalarFloor

namespace PurePeriods

/-- The retained scaled inverse certificate on A. -/
public abbrev aInverse {g : Nat} (periods : PurePeriods g) : ScaledInverseCertificate periods.aMatrix :=
  periods.normalized.aInverse

/-- The retained normalized period matrix `Ω = A⁻¹ B`. -/
public abbrev omega {g : Nat} (periods : PurePeriods g) : NamedMatrix g :=
  periods.normalized.omega

/-- Defining equation `Ω = A⁻¹ B`. -/
public theorem omega_eq {g : Nat} (periods : PurePeriods g) :
    periods.omega = normalize periods.aMatrix periods.bMatrix periods.aInverse :=
  periods.normalized.omega_eq

/-- The synchronized tail quotient certifying strict positivity of `Im(Ω)`. -/
public abbrev synchronized {g : Nat} (periods : PurePeriods g) :
    TailSynchronizedPreparation periods.aMatrix periods.bMatrix periods.scalarFloor :=
  periods.normalized.synchronized

/-- First Riemann bilinear relation `A Bᵀ = B Aᵀ`. -/
public abbrev periodRelation {g : Nat} (periods : PurePeriods g) :
    MatrixEquivalent (matrixMul periods.aMatrix (transpose periods.bMatrix))
      (matrixMul periods.bMatrix (transpose periods.aMatrix)) :=
  periods.normalized.periodRelation

/-- Symmetry `Ω = Ωᵀ` of the normalized period matrix. -/
public abbrev symmetry {g : Nat} (periods : PurePeriods g) :
    MatrixEquivalent periods.omega (transpose periods.omega) :=
  periods.normalized.symmetry

end PurePeriods

/-- Closed `Prop` packaging the finite-region (ordinary + cap + outer-fan) dyadic wedge bounds. -/
@[expose] public def FiniteWedgeValid
    {vertices finiteVertices sourceCount capCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    (ordVal : Nat → Fin g → Fin sourceCount → PrimitiveValues 3)
    (capVal : Nat → Fin g → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (fanN2 : Fin capCount → Nat) (fanN3 : (r : Fin capCount) → Fin (fanN2 r) → Nat)
    (fanOrdAt : (r : Fin capCount) → (i : Fin (fanN2 r)) → Fin (fanN3 r i) → SourceEdge sourceCount)
    (fanCapAt : (r : Fin capCount) → (i : Fin (fanN2 r)) → Fin (fanN3 r i) → SourceEdge (triangles r).length)
    (first last : Fin g) (t : Rational) (stage : Nat)
    (ordRead : Fin sourceCount → Canonical → PrimitivePoint)
    (capRead : (row : Fin capCount) → Fin (triangles row).length → Canonical → PrimitivePoint)
    (ordPt : Fin sourceCount → Fin 3 → Canonical)
    (capPt : (row : Fin capCount) → Fin (triangles row).length → Fin 3 → Canonical)
    (dOrd dCap : Nat) : Prop :=
  (∀ d, dOrd ≤ d → ∀ i : Fin sourceCount,
    triangleWedgeArea ⟨ordVal stage first i 0, ordVal stage last i 0⟩
      ⟨ordVal stage first i 1, ordVal stage last i 1⟩
      ⟨ordVal stage first i 2, ordVal stage last i 2⟩ =
      triangleWedgeArea (ordRead i (ordPt i 0)) (ordRead i (ordPt i 1)) (ordRead i (ordPt i 2)) ∧
    normSq (dyadicTriangleBoundaryWedge (ordRead i) (ordPt i 0) (ordPt i 1) (ordPt i 2) d) ≤ t) ∧
  (∀ d, dCap ≤ d → ∀ (r : Fin capCount) (i : Fin (triangles r).length),
    triangleWedgeArea ⟨capVal stage first r i 0, capVal stage last r i 0⟩
      ⟨capVal stage first r i 1, capVal stage last r i 1⟩
      ⟨capVal stage first r i 2, capVal stage last r i 2⟩ =
      triangleWedgeArea (capRead r i (capPt r i 0)) (capRead r i (capPt r i 1)) (capRead r i (capPt r i 2)) ∧
    normSq (dyadicTriangleBoundaryWedge (capRead r i) (capPt r i 0) (capPt r i 1) (capPt r i 2) d) ≤ t) ∧
  (∀ d (c : SourceContact surface.faces),
    c.left.last = cyclicSuccessor (by decide) c.left.first ∧
      c.right.last = cyclicSuccessor (by decide) c.right.first →
    normSq (dyadicDefectOf ordRead ordPt d c.left + dyadicDefectOf ordRead ordPt d c.right) ≤ t) ∧
  (∀ d, dCap ≤ d → ∀ (c : SourceContact finite.attachment.indexed.faces),
    sourceCount ≤ c.left.source.val → sourceCount ≤ c.right.source.val →
    c.left.last = cyclicSuccessor (by decide) c.left.first ∧
      c.right.last = cyclicSuccessor (by decide) c.right.first →
    ∃ (row : Fin capCount) (e1 e2 : SourceEdge (triangles row).length),
      c.left = finite.embedSource (.inr ⟨row, e1⟩) ∧
      c.right = finite.embedSource (.inr ⟨row, e2⟩) ∧
      normSq (dyadicDefectOf (capRead row) (capPt row) d e1 +
        dyadicDefectOf (capRead row) (capPt row) d e2) ≤ t) ∧
  (∃ dFan : Nat, ∀ d, dFan ≤ d → ∀ (r : Fin capCount) (i : Fin (fanN2 r)) (k : Fin (fanN3 r i)),
    normSq (dyadicDefectOf ordRead ordPt d (fanOrdAt r i k) +
      dyadicDefectOf (capRead r) (capPt r) d (fanCapAt r i k)) ≤ t)

/-- Closed `Prop` packaging the infinity-disk face and radial-contact dyadic wedge bounds. -/
@[expose] public def DiskWedgeValid
    {finiteVertices diskCount g : Nat}
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (diskAt : (row : Fin diskCount) → Disk row (words row))
    (diskVal : Nat → Fin g → (row : Fin diskCount) → Fin (diskAt row).1.length → PrimitiveValues 3)
    (first last : Fin g) (t : Rational) (stage : Nat)
    (diskRead : (row : Fin diskCount) → Fin (diskAt row).1.length → Canonical → PrimitivePoint)
    (diskPt : (row : Fin diskCount) → Fin (diskAt row).1.length → Fin 3 → Canonical)
    (dDisk : Nat) : Prop :=
  (∀ d, dDisk ≤ d → ∀ (c : Fin diskCount) (i : Fin (diskAt c).1.length),
    triangleWedgeArea ⟨diskVal stage first c i 0, diskVal stage last c i 0⟩
      ⟨diskVal stage first c i 1, diskVal stage last c i 1⟩
      ⟨diskVal stage first c i 2, diskVal stage last c i 2⟩ =
      triangleWedgeArea (diskRead c i (diskPt c i 0)) (diskRead c i (diskPt c i 1)) (diskRead c i (diskPt c i 2)) ∧
    normSq (dyadicTriangleBoundaryWedge (diskRead c i) (diskPt c i 0) (diskPt c i 1) (diskPt c i 2) d) ≤ t) ∧
  (∀ d (row : Fin diskCount) (c : SourceContact (diskAt row).2.val.triangulation.faces),
    normSq (dyadicDefectOf (diskRead row) (diskPt row) d c.left +
      dyadicDefectOf (diskRead row) (diskPt row) d c.right) ≤ t)

/-- Closed `Prop` packaging the infinity-rim mixed contact dyadic wedge bound. -/
@[expose] public def RimWedgeValid
    {finiteVertices sourceCount diskCount : Nat}
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (diskAt : (row : Fin diskCount) → Disk row (words row))
    (rimN2 : Fin diskCount → Nat)
    (rimOrdAt : (c : Fin diskCount) → Fin (rimN2 c) → SourceEdge sourceCount)
    (rimDiskAt : (c : Fin diskCount) → Fin (rimN2 c) → SourceEdge (diskAt c).1.length)
    (t : Rational)
    (ordRead : Fin sourceCount → Canonical → PrimitivePoint)
    (diskRead : (row : Fin diskCount) → Fin (diskAt row).1.length → Canonical → PrimitivePoint)
    (ordPt : Fin sourceCount → Fin 3 → Canonical)
    (diskPt : (row : Fin diskCount) → Fin (diskAt row).1.length → Fin 3 → Canonical) : Prop :=
  ∃ dRim : Nat, ∀ d, dRim ≤ d → ∀ (c : Fin diskCount) (p : Fin (rimN2 c)),
    normSq (dyadicDefectOf ordRead ordPt d (rimOrdAt c p) +
      dyadicDefectOf (diskRead c) (diskPt c) d (rimDiskAt c p)) ≤ t

end Purelib.Curves.Superelliptic.Periods.HigherDegree
