module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Affine
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.AffineOffset.Comparison
public import Purelib.Geometry.Surfaces.Implicit.Jet.Transversal.Paired
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective.Transversal
public import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.TangentComparisonBounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Paired bounds on the actual original affine-anchored pullback frames -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Arithmetic (addConstant addConstant_contains scale scale_contains sub sub_contains)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {lifted : FaceLift prepared face weights}

/-- The new basis direction uses the exact original column and the two original face vectors. -/
public def pullbackTangent (matrix : Matrix2 Rational) (tangents : Fin 2 → Vector3 Rational)
    (direction : Fin 2) : Vector3 Rational :=
  Fin.cases ((tangents 0).scale matrix.a |>.add ((tangents 1).scale matrix.c))
    (fun _ => ((tangents 0).scale matrix.b).add ((tangents 1).scale matrix.d)) direction

/-- The first transformed direction uses the first original matrix column. -/
public theorem pullbackTangent_zero (matrix : Matrix2 Rational) (tangents : Fin 2 → Vector3 Rational) :
    pullbackTangent matrix tangents 0 = ((tangents 0).scale matrix.a).add ((tangents 1).scale matrix.c) := (rfl)

/-- The second transformed direction uses the second original matrix column. -/
public theorem pullbackTangent_one (matrix : Matrix2 Rational) (tangents : Fin 2 → Vector3 Rational) :
    pullbackTangent matrix tangents 1 = ((tangents 0).scale matrix.b).add ((tangents 1).scale matrix.d) := (rfl)

/-- Projecting an exact linear combination gives the original corresponding corrected combination. -/
private theorem tangent_linear (gradient clock first last : Vector3 Rational) (a b : Rational) :
    Transversal.tangent gradient clock ((first.scale a).add (last.scale b)) =
      ((Transversal.tangent gradient clock first).scale a).add ((Transversal.tangent gradient clock last).scale b) := by
  rw [Transversal.tangent_eq, Transversal.tangent_eq, Transversal.tangent_eq,
    Vector3.dot_add_right, Vector3.dot_scale_right, Vector3.dot_scale_right]
  simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.sub, Vector3.scale] <;> ring1

namespace CrossingSample

variable {depth : Nat}

/-- The anchored pullback combines the retained affine edge and the actual finite clock displacement. -/
public def pulledAnchor (sample : lifted.CrossingSample depth) (matrix : Matrix2 Rational) (direction : Fin 2) :
    Vector3 Rational :=
  let shift := sample.bracket.interval.lower - lifted.point.mass lifted.readings.label true
  (pullbackTangent matrix lifted.affineTangent direction).add
    ((pullbackTangent matrix lifted.clockTangent direction).scale shift)

/-- Correcting the original pulled basis agrees with correcting the affine-anchored basis. -/
public theorem pulledAnchor_eq_corrected (sample : lifted.CrossingSample depth) (matrix : Matrix2 Rational)
    (gradient : Vector3 Rational) (regular : gradient.dot lifted.clockDirection ≠ 0) (direction : Fin 2) :
    Transversal.tangent gradient lifted.clockDirection (sample.pulledAnchor matrix direction) =
      Transversal.tangent gradient lifted.clockDirection
        (pullbackTangent matrix (fun index => lifted.chartTangent index sample.bracket.interval.lower) direction) := by
  let clock := lifted.clockDirection
  let time := sample.bracket.interval.lower
  let shift := time - lifted.point.mass lifted.readings.label true
  let original := fun index => lifted.chartTangent index time
  let anchor := fun index => (lifted.affineTangent index).add ((lifted.clockTangent index).scale shift)
  have paid (index : Fin 2) :
      Transversal.tangent gradient clock (anchor index) = Transversal.tangent gradient clock (original index) :=
    (lifted.correctedTangent_affineOffset gradient regular index time).symm
  have zeroOrOne : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  rcases zeroOrOne direction with rfl | rfl
  · have read : sample.pulledAnchor matrix 0 = ((anchor 0).scale matrix.a).add ((anchor 1).scale matrix.c) := by
      unfold pulledAnchor anchor
      rw [pullbackTangent_zero, pullbackTangent_zero]
      apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale] <;> ring1
    rw [read, tangent_linear, paid 0, paid 1]
    exact (tangent_linear gradient clock (original 0) (original 1) matrix.a matrix.c).symm
  · have read : sample.pulledAnchor matrix 1 = ((anchor 0).scale matrix.b).add ((anchor 1).scale matrix.d) := by
      unfold pulledAnchor anchor
      rw [pullbackTangent_one, pullbackTangent_one]
      apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale] <;> ring1
    rw [read, tangent_linear, paid 0, paid 1]
    exact (tangent_linear gradient clock (original 0) (original 1) matrix.b matrix.d).symm

variable {lastInput : SectionInput box} {lastPrepared : Prepared lastInput equation}
  {lastFace : Fin lastPrepared.flat.faceCount} {lastWeights : Fin 3 → Rational}
  {lastLift : FaceLift lastPrepared lastFace lastWeights} {lastDepth : Nat}
  {left : lifted.CrossingSample depth} {right : lastLift.CrossingSample lastDepth}
  {firstRanges : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))}
  {lastRanges : DerivativeRanges equation (lastInput.partition.leaves.get (divNat lastLift.cell))}

/-- The original signed difference of the two anchored basis directions contains both original clock corrections. -/
private def pulledAnchorChange (left : lifted.CrossingSample depth) (right : lastLift.CrossingSample lastDepth)
    (before after : Matrix2 Rational) (direction : Fin 2) : Fin 3 → Bounds :=
  let leftClock := left.affineClockOffset
  let rightClock := right.affineClockOffset
  let a := pullbackTangent before lifted.affineTangent direction
  let b := pullbackTangent after lastLift.affineTangent direction
  let c := pullbackTangent before lifted.clockTangent direction
  let d := pullbackTangent after lastLift.clockTangent direction
  fun axis => addConstant (sub (scale (spatialCoordinate d axis) rightClock)
      (scale (spatialCoordinate c axis) leftClock)) (spatialCoordinate (b.sub a) axis)

/-- Compare the actual anchored directions by subtracting affine edges and the two signed clock corrections. -/
private theorem pulledAnchorChange_contains (left : lifted.CrossingSample depth)
    (right : lastLift.CrossingSample lastDepth) (before after : Matrix2 Rational) (direction : Fin 2) (axis : Fin 3) :
    (pulledAnchorChange left right before after direction axis).Contains
      (spatialCoordinate ((right.pulledAnchor after direction).sub (left.pulledAnchor before direction)) axis) := by
  let a := pullbackTangent before lifted.affineTangent direction
  let b := pullbackTangent after lastLift.affineTangent direction
  let c := pullbackTangent before lifted.clockTangent direction
  let d := pullbackTangent after lastLift.clockTangent direction
  let l := left.bracket.interval.lower - lifted.point.mass lifted.readings.label true
  let r := right.bracket.interval.lower - lastLift.point.mass lastLift.readings.label true
  have difference := sub_contains (scale_contains (spatialCoordinate d axis) _ right.affineClockOffset_contains)
    (scale_contains (spatialCoordinate c axis) _ left.affineClockOffset_contains)
  have shifted := addConstant_contains _ (spatialCoordinate (b.sub a) axis) difference
  have read : spatialCoordinate d axis * r - spatialCoordinate c axis * l + spatialCoordinate (b.sub a) axis =
      spatialCoordinate ((right.pulledAnchor after direction).sub (left.pulledAnchor before direction)) axis := by
    unfold pulledAnchor
    rw [coordinate_sub, coordinate_sub, coordinate_add, coordinate_add, coordinate_scale, coordinate_scale]
    unfold a b c d l r
    ring1
  exact read ▸ shifted

/-- The original derivative bands enclose the actual change in the native ambient gradient. -/
private theorem ambientGradientGap (pair : AffinePair left right)
    (first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell)))
    (last : DerivativeRanges equation (lastInput.partition.leaves.get (divNat lastLift.cell))) (axis : Fin 3) :
    (pair.polynomialChange (equation.coordinateDerivative axis)).Contains
      (spatialCoordinate ((PolynomialJet.gradient last 2 right.point).sub
        (PolynomialJet.gradient first 2 left.point)) axis) := by
  rw [coordinate_sub, PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  have axes : graphAxes 2 = ⟨0, 1, 2⟩ := rfl
  rw [axes]
  let eval (point : Fin 3 → Rational) (coordinate : Fin 3) := (equation.coordinateDerivative coordinate).eval point
  change (pair.polynomialChange (equation.coordinateDerivative axis)).Contains
    (spatialCoordinate (⟨eval right.point 0, eval right.point 1, eval right.point 2⟩ : Vector3 Rational) axis -
      spatialCoordinate (⟨eval left.point 0, eval left.point 1, eval left.point 2⟩ : Vector3 Rational) axis)
  rw [spatialCoordinate_assembled, spatialCoordinate_assembled]
  exact pair.polynomialChange_contains _

namespace AffinePair

/-- Compute the signed gap between two actual corrected pullback directions for the same overlay coordinates. -/
public def pulledTangentDifference (pair : AffinePair left right)
    (first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell)))
    (last : DerivativeRanges equation (lastInput.partition.leaves.get (divNat lastLift.cell)))
    (before after : Matrix2 Rational) (direction : Fin 2) : Fin 3 → Bounds :=
  let g₁ := PolynomialJet.gradient first 2 left.point
  let g₂ := PolynomialJet.gradient last 2 right.point
  Transversal.tangentDifference g₁ g₂ lifted.clockDirection lastLift.clockDirection (left.pulledAnchor before direction)
    (fun axis => pair.polynomialChange (equation.coordinateDerivative axis))
    (pulledAnchorChange left right before after direction)

/-- The signed allowance uses the actual original jets, original clock directions, and original pulled tangents. -/
public theorem pulledTangentDifference_contains (pair : AffinePair left right)
    (first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell)))
    (last : DerivativeRanges equation (lastInput.partition.leaves.get (divNat lastLift.cell)))
    (before after : Matrix2 Rational) (direction : Fin 2)
    (firstPivot : (PolynomialJet.gradient first 2 left.point).dot lifted.clockDirection ≠ 0)
    (lastPivot : (PolynomialJet.gradient last 2 right.point).dot lastLift.clockDirection ≠ 0) (axis : Fin 3) :
    let u := pullbackTangent before (fun index => lifted.chartTangent index left.bracket.interval.lower) direction
    let v := pullbackTangent after (fun index => lastLift.chartTangent index right.bracket.interval.lower) direction
    let g := PolynomialJet.gradient first 2 left.point
    let h := PolynomialJet.gradient last 2 right.point
    (pair.pulledTangentDifference first last before after direction axis).Contains
      (spatialCoordinate ((Transversal.tangent h lastLift.clockDirection v).sub
        (Transversal.tangent g lifted.clockDirection u)) axis) := by
  have paid := Transversal.tangentDifference_contains (PolynomialJet.gradient first 2 left.point)
    (PolynomialJet.gradient last 2 right.point) lifted.clockDirection lastLift.clockDirection
    (left.pulledAnchor before direction) (right.pulledAnchor after direction)
    (fun axis => pair.polynomialChange (equation.coordinateDerivative axis))
    (pulledAnchorChange left right before after direction) firstPivot lastPivot
    (ambientGradientGap pair first last) (pulledAnchorChange_contains left right before after direction) axis
  rw [left.pulledAnchor_eq_corrected before _ firstPivot, right.pulledAnchor_eq_corrected after _ lastPivot] at paid
  exact paid

/-- The retained signed frame differences pay a single horizontal Jacobian comparison. -/
public def pulledHorizontalDifference (pair : AffinePair left right)
    (first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell)))
    (last : DerivativeRanges equation (lastInput.partition.leaves.get (divNat lastLift.cell)))
    (before after : Matrix2 Rational) : Bounds :=
  let g := PolynomialJet.gradient first 2 left.point
  let h := PolynomialJet.gradient last 2 right.point
  let u := pullbackTangent before (fun index => lifted.chartTangent index left.bracket.interval.lower) 0
  let v := pullbackTangent after (fun index => lastLift.chartTangent index right.bracket.interval.lower) 1
  Transversal.horizontalDifference (Transversal.tangent g lifted.clockDirection u)
    (Transversal.tangent h lastLift.clockDirection v)
    (pair.pulledTangentDifference first last before after 0) (pair.pulledTangentDifference first last before after 1)

/-- The paired signed determinant is the actual Gauss-map horizontal projection scale difference. -/
public theorem pulledHorizontalDifference_contains (pair : AffinePair left right)
    (first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell)))
    (last : DerivativeRanges equation (lastInput.partition.leaves.get (divNat lastLift.cell)))
    (before after : Matrix2 Rational)
    (firstPivot : (PolynomialJet.gradient first 2 left.point).dot lifted.clockDirection ≠ 0)
    (lastPivot : (PolynomialJet.gradient last 2 right.point).dot lastLift.clockDirection ≠ 0) :
    let u := pullbackTangent before (fun index => lifted.chartTangent index left.bracket.interval.lower)
    let v := pullbackTangent after (fun index => lastLift.chartTangent index right.bracket.interval.lower)
    let g := PolynomialJet.gradient first 2 left.point
    let h := PolynomialJet.gradient last 2 right.point
    (pair.pulledHorizontalDifference first last before after).Contains
      (GaussMap.projectionScale h lastLift.clockDirection (v 0) (v 1) -
        GaussMap.projectionScale g lifted.clockDirection (u 0) (u 1)) := by
  intro u v g h
  rw [GaussMap.projectionScale_eq_horizontal _ _ _ _ lastPivot,
    GaussMap.projectionScale_eq_horizontal _ _ _ _ firstPivot]
  exact Transversal.horizontalDifference_contains
    (Transversal.tangent g lifted.clockDirection (u 0)) (Transversal.tangent h lastLift.clockDirection (v 0))
    (Transversal.tangent g lifted.clockDirection (u 1)) (Transversal.tangent h lastLift.clockDirection (v 1))
    _ _ (pair.pulledTangentDifference_contains first last before after 0 firstPivot lastPivot)
    (pair.pulledTangentDifference_contains first last before after 1 firstPivot lastPivot)

end AffinePair
end CrossingSample
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
