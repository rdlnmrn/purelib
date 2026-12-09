module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Embedding
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Readings
public import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original triangular face seams of saved curved strip images

The same original cyclic quadrilateral uses the rectangle corners
(1,1), (0,1), (0,0), (1,0). Its diagonal has identical strip parameters.
Its cyclic radial seam has boundary times one and zero at the same fibre.
All comparisons consume actual saved image caches; no new strip, packet,
cap coordinate, endpoint bank or topological surface is constructed.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Approximation.Rational
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

open Purelib.Geometry.Rational.Polygon.Collar
  (stripParameters stripParameters_unit stripParameters_diagonal stripParameters_source stripParameters_target)

namespace StripCoordinate

/-- The two original triangular diagonal occurrences compare their actual saved paired images.

The exact function view retains both supplied preparations and image
caches. Their two parameter pairs are the same original strip point;
only the named programs are compared, without identifying finite samples.
-/
@[expose] public def DiagonalImages
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Type 3 :=
  ∀ (_bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (index : Fin G.polygon.joinedReadings.length)
    (outer : Fraction.Rational) (_outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    {firstUnit : 0 ≤ (stripParameters 0 outer 1).1 ∧ (stripParameters 0 outer 1).1 ≤ 1}
    {lastUnit : 0 ≤ (stripParameters 1 outer 0).1 ∧ (stripParameters 1 outer 0).1 ≤ 1}
    (first : Preparation G.polygon index (stripParameters 0 outer 1).1 firstUnit)
    (last : Preparation G.polygon index (stripParameters 1 outer 0).1 lastUnit)
    (firstRetained : StripCoordinate G first (stripParameters 0 outer 1).2)
    (lastRetained : StripCoordinate G last (stripParameters 1 outer 0).2),
    NamedEquivalent firstRetained.image.1.name lastRetained.image.1.name ×
      NamedEquivalent firstRetained.image.2.name lastRetained.image.2.name

/-- Both actual saved triangular diagonal images agree by their original same-edge contact.

The exact two coefficient readbacks construct contact and fibre equality
internally. The original image comparison retains each supplied inverse
cache and both independent input schedules.
-/
public def diagonal_images
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : DiagonalImages G := by
  intro bank index outer outerUnit firstUnit lastUnit first last firstRetained lastRetained
  have parameters := stripParameters_diagonal outer
  have firstFibreUnit := (stripParameters_unit 0 outerUnit
    (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, Basic.le_refl _⟩)).2
  have lastFibreUnit := (stripParameters_unit 1 outerUnit
    (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨Basic.le_refl _, by decide⟩)).2
  exact image_equivalent_of_contact G bank index index (uUnit := firstUnit) (vUnit := lastUnit) first last
    (stripParameters 0 outer 1).2 (stripParameters 1 outer 0).2 firstFibreUnit lastFibreUnit
    firstRetained lastRetained (.inl ⟨rfl, congrArg Prod.fst parameters⟩) (congrArg Prod.snd parameters)

/-- The two original cyclic radial occurrences compare their actual saved paired images.

The first occurrence closes the second face at boundary time one; the
next occurrence follows the first face at time zero with complementary
side parameter. Their common fibre is retained throughout the comparison.
-/
@[expose] public def RadialImages
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Type 3 :=
  ∀ (_bank : {actual : EndpointBank G.polygon //
      actual = EndpointBank.ofPolygon G.polygon
        G.collar.count G.collar.count_eq})
    (index : Fin G.polygon.joinedReadings.length)
    (time : Fraction.Rational) (_unit : 0 ≤ time ∧ time ≤ 1)
    {firstUnit : 0 ≤ (stripParameters 1 (1 - time) 1).1 ∧ (stripParameters 1 (1 - time) 1).1 ≤ 1}
    {lastUnit : 0 ≤ (stripParameters 0 1 (1 - time)).1 ∧ (stripParameters 0 1 (1 - time)).1 ≤ 1}
    (first : Preparation G.polygon index (stripParameters 1 (1 - time) 1).1 firstUnit)
    (last : Preparation G.polygon
      (Successor.cyclicSuccessor G.polygon.joinedReadings_pos index)
      (stripParameters 0 1 (1 - time)).1 lastUnit)
    (firstRetained : StripCoordinate G first (stripParameters 1 (1 - time) 1).2)
    (lastRetained : StripCoordinate G last (stripParameters 0 1 (1 - time)).2),
    NamedEquivalent firstRetained.image.1.name lastRetained.image.1.name ×
      NamedEquivalent firstRetained.image.2.name lastRetained.image.2.name

/-- Both actual saved radial images agree by their original cyclic endpoint contact.

Only scalar coefficient identities are transported. The original contact
comparison supplies its same endpoint programs and independent requested
observations; no image or packet is prepared again.
-/
public def radial_images
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : RadialImages G := by
  intro bank index time unit firstUnit lastUnit first last firstRetained lastRetained
  have complementUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  have oneUnit : (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 := ⟨by decide, Basic.le_refl _⟩
  have firstRead := stripParameters_target time
  have lastRead := stripParameters_source (1 - time)
  have fibres : (stripParameters 1 (1 - time) 1).2 = (stripParameters 0 1 (1 - time)).2 :=
    (congrArg Prod.snd firstRead).trans
      ((show time = 1 - (1 - time) by ring1).trans (congrArg Prod.snd lastRead).symm)
  exact image_equivalent_of_contact G bank index
    (Successor.cyclicSuccessor G.polygon.joinedReadings_pos index)
    (uUnit := firstUnit) (vUnit := lastUnit) first last
    (stripParameters 1 (1 - time) 1).2 (stripParameters 0 1 (1 - time)).2
    (stripParameters_unit 1 complementUnit oneUnit).2 (stripParameters_unit 0 oneUnit complementUnit).2
    firstRetained lastRetained
    (.inr (.inl ⟨rfl, congrArg Prod.fst firstRead, congrArg Prod.fst lastRead⟩)) fibres

section OuterSide

variable {square : Geometry.Rational.Box} {outerOverlaps : BranchOverlaps cycle start square}

/-- The actual outer strip image compares with both original signed packet point programs.

The complete function view retains the supplied strip image and the
same BoundaryCurve preparation. Its original row, signed occurrence,
sheet and dyadic time are those of subdivision; no coordinate, packet
reading or endpoint stream is produced by the comparison.
-/
@[expose] public def OuterPacketImages
    (G : Collar.SeparatedBalancedPreparation cycle outerOverlaps requested) : Type 2 :=
  ∀ {index : Fin G.polygon.joinedReadings.length}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation G.polygon index time unit)
    (retained : StripCoordinate G prepared 1),
    NamedEquivalent retained.image.1.name
      (Approximation.Gaussian.Name.Basic.Named.exact
        ((boundary.occurrence (cycle.source (row G.polygon index)).position).point
          (BoundaryCurve.parameter G.polygon index time))) ×
    NamedEquivalent retained.image.2.name
      (prepared.readings.samples (row G.polygon index)).value.name

/-- Both actual outer image channels agree with their same original signed packet point programs.

The original outer-fibre comparison consumes the saved input and inverse
caches. Its paired comparisons then return the exact affine base and
the same signed value stored by the supplied packet reading, without
changing either input's independent residual schedule.
-/
public def outer_packet_images
    (G : Collar.SeparatedBalancedPreparation cycle outerOverlaps requested) : OuterPacketImages G := by
  intro index time unit prepared retained
  let compared := retained.one_image
  let original := prepared.packet_images
  exact ⟨compared.1.trans original.1, compared.2.trans original.2⟩

end OuterSide

end StripCoordinate

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
