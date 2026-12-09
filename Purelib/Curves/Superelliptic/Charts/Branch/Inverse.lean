module

public import Purelib.Curves.Superelliptic.Charts.Branch.Samples
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box

/-! # The original higher-degree inverse and its cached branch coordinates -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.RootIsolation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {family : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}

/-- Read the original winding track of one retained higher-degree branch occurrence. -/
public def inverseTrack (family : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) : Track.Basic.WindingOneTrack curve.polynomial
      (largeSquareBox curve.polynomial) := by
  cases family with
  | mk _ roots _ _ =>
    cases roots with
    | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
    | higher roots _ => exact roots.trackAt index

/-- Read the original indexed inverse neighborhood without constructing a new track or inverse. -/
public def inverseNeighborhood (family : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) :
    Track.Inverse.Neighborhood (family.inverseTrack higher index) (family.separation higher) := by
  cases family with
  | mk _ roots _ realization =>
    cases roots with
    | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
    | higher _ _ => exact realization.get index

namespace Coordinate

open Owner.Local.Fibre
open Track.Inverse.Neighborhood (Sample)

variable {point : Canonical} {inside : (family.box index).Contains point}

/-- Transport the same complete coordinate cache along equality of its original neighborhood. -/
public def castNeighborhoods (coordinate : Coordinate family index point inside)
    {other : Neighborhoods curve} (same : family = other) :
    Coordinate other index point (same ▸ inside) := by
  cases same
  exact coordinate

/-- Transport along neighborhood equality preserves every actual paid base reading. -/
public theorem castNeighborhoods_paidReading (coordinate : Coordinate family index point inside)
    {other : Neighborhoods curve} (same : family = other) (stage : Nat) :
    (coordinate.castNeighborhoods same).paidReading stage = coordinate.paidReading stage := by
  cases same
  rfl

/-- Read the stored inverse coordinate at the actual original sheet-power target. -/
public def inverseCoordinate (coordinate : Coordinate family index point inside)
    (higher : 1 < curve.polynomial.natDegree) :
    Neighborhood.Coordinate (family.inverseNeighborhood higher index).fibre (point ^ sheets)
      ((family.inverseNeighborhood higher index).fibre.power_inside ⟨sheets, family.sheetsPositive⟩ point
        (by
          cases family with
          | mk _ roots _ _ =>
            cases roots with
            | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
            | higher _ _ => exact inside)) := by
  cases family with
  | mk _ roots _ _ =>
    cases roots with
    | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
    | higher _ _ => exact coordinate.original

/-- Reading the actual saved inverse at its paid stage gives the original branch coefficient input. -/
public theorem inverseSample_reading (coordinate : Coordinate family index point inside)
    (higher : 1 < curve.polynomial.natDegree) (stage : Nat) :
    (Sample.ofCoordinate (neighborhood := family.inverseNeighborhood higher index)
      (coordinate.inverseCoordinate higher) stage).reading = coordinate.paidReading stage := by
  cases family with
  | mk _ roots _ _ =>
    cases roots with
    | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
    | higher _ _ => rfl

/-- The actual paid branch base remains inside its original polynomial isolation square at every stage. -/
public theorem paidReading_inside_largeSquare (coordinate : Coordinate family index point inside)
    (higher : 1 < curve.polynomial.natDegree) (stage : Nat) :
    (largeSquareBox curve.polynomial).Contains (coordinate.paidReading stage) := by
  let neighborhood := family.inverseNeighborhood higher index
  let sample := Sample.ofCoordinate (neighborhood := neighborhood) (coordinate.inverseCoordinate higher) stage
  exact (congrArg (largeSquareBox curve.polynomial).Contains (coordinate.inverseSample_reading higher stage)).mp
    (neighborhood.state.refinesAmbient.contains sample.reading_inside)

/-- Transport this same inverse cache from the zero sheet power to the literal zero target. -/
public def zeroTarget (coordinate : Coordinate family index 0 (family.zero_inside index))
    (higher : 1 < curve.polynomial.natDegree) :
    Neighborhood.Coordinate (family.inverseNeighborhood higher index).fibre 0
      (family.inverseNeighborhood higher index).fibre.zero_inside := by
  let inverse := family.inverseNeighborhood higher index
  let transport {first second : Canonical} {firstInside : inverse.fibre.box.Contains first}
      {secondInside : inverse.fibre.box.Contains second} (same : first = second)
      (original : Neighborhood.Coordinate inverse.fibre first firstInside) :
      Neighborhood.Coordinate inverse.fibre second secondInside := by
    cases same
    exact original
  exact transport (zero_pow (Nat.ne_of_gt family.sheetsPositive)) (coordinate.inverseCoordinate higher)

end Coordinate

end Purelib.Curves.Superelliptic.Branches.Neighborhoods
