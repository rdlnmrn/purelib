module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.FaceSum
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # The signed energy of an attached family in its original face order -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.Integration.Energy
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)

variable {original target sourceCount count : Nat}
  {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}
  (family : FamilyPreparation source vertex selected remaining count triangles)
  (ordinary : Fin sourceCount → PrimitiveValues 3)
  (caps : (row : Fin count) → Fin (triangles row).length → PrimitiveValues 3)

/-- The signed energy of the three ordered primitive corner values. -/
@[expose] public def cornerEnergy (values : PrimitiveValues 3) : Rational :=
  AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
    (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))

/-- The exact attached energy is the original prefix energy plus the sum of the native row energies.

Each appended summand is read at its original bounded row and local face.
The retained decoder and its inverse preserve all three ordered corners.
-/
public theorem cornerEnergy_sum_by_row :
    sumFin (fun index => cornerEnergy (family.cornerValues ordinary caps index)) =
      sumFin (fun index => cornerEnergy (ordinary index)) +
        sumFin (fun row => sumFin (fun face => cornerEnergy (caps row face))) := by
  exact family.sum_faces_by_row _ _ _
    (fun index => congrArg cornerEnergy (family.cornerValues_ordinary ordinary caps index))
    (fun row face => congrArg cornerEnergy (family.cornerValues_cap ordinary caps row face))

/-- The entire attached signed energy retains the ordinary floor less the native row losses.

Each loss pays the complete original ordered row. The comparison uses
one term per cap row, including when that row contains multiple faces.
-/
public theorem cornerEnergy_lower_of_row_losses (ordinaryFloor : Rational) (loss : Fin count → Rational)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun index => cornerEnergy (ordinary index)))
    (capsPaid : ∀ row, -loss row ≤ sumFin (fun face => cornerEnergy (caps row face))) :
    ordinaryFloor - sumFin loss ≤ sumFin (fun index => cornerEnergy (family.cornerValues ordinary caps index)) := by
  have paid := IndexedBudget.sumFin_le capsPaid
  have negative := (sumFin_neg loss).symm.le.trans paid
  exact (Purelib.Data.Rat.Fraction.Arithmetic.sub_eq_add_neg_direct _ _).le.trans
    ((Arithmetic.add_le_add_direct ordinaryPaid negative).trans_eq
      (family.cornerEnergy_sum_by_row ordinary caps).symm)

/-- A strict payment from the ordinary floor leaves the attached signed energy positive. -/
public theorem cornerEnergy_positive_of_row_losses (ordinaryFloor : Rational) (loss : Fin count → Rational)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun index => cornerEnergy (ordinary index)))
    (capsPaid : ∀ row, -loss row ≤ sumFin (fun face => cornerEnergy (caps row face)))
    (afforded : sumFin loss < ordinaryFloor) :
    0 < sumFin (fun index => cornerEnergy (family.cornerValues ordinary caps index)) :=
  (Arithmetic.sub_pos_direct afforded).trans_le (family.cornerEnergy_lower_of_row_losses ordinary caps
    ordinaryFloor loss ordinaryPaid capsPaid)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation
