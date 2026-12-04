module

import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Height.Inspection
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Height.Samples
import Purelib.Geometry.Space.Torus.Parametrization
import Purelib.Geometry.Gaussian.UnitCircle.Stereographic
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Data.Fin
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Fin.Cases

/-! Exact signed normal preimages of an actual ring torus, including a shared leaf cut. -/

namespace TestPurelib.Geometry.ImplicitGaussPreimages

open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Sign.Basic (sign)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Stereographic (unitQuarterPoint unitQuarterPoint_unit)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.GaussMap
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation

/-- The fixed ring torus has major radius two and tube radius one. -/
private def radii : Torus.Radii := ⟨2, 1, by decide +kernel, by decide +kernel⟩

/-- Compare the original gradient to the two rays along the same rational direction. -/
private def system := NormalEquations.build (Torus.equation radii) ⟨3 / 4, 0⟩

/-- Take a rational cube centered at the original candidate preimage. -/
private def smallBox (point : Vector3 Rational) : Box :=
  let center := spatialCoordinate point
  Box.between (fun axis => center axis - 1 / 512) (fun axis => center axis + 1 / 512)

/-- Retain the candidate only in a leaf containing its actual original coordinates. -/
private def candidate (box : Box) (point : Vector3 Rational) :
    Option {point : Vector3 Rational // box.Contains (spatialCoordinate point)} :=
  let holds := fun axis : Fin 3 => (box.axis axis).Contains (spatialCoordinate point axis)
  if a : holds 0 then if b : holds 1 then if c : holds 2 then
    some ⟨point, by
      intro axis
      rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
      · exact a
      · exact b
      · exact c⟩
  else none else none else none

/-- Check both sides of the original shared cut and count each signed preimage by its actual owner. -/
private def read (point : Vector3 Rational) : Option (Int × Int) :=
  let partition := Box.Partition.bisect [1] (smallBox point)
  let census := Census.inspect system partition fun index => candidate (partition.leaves.get index) point
  match census.verify with
  | .invalid _ _ => none
  | .valid paid => some (census.signedCount paid true, census.signedCount paid false)

/-- Compare the two signed counts directly by their integer constructors and magnitudes. -/
private def hasCounts (point : Vector3 Rational) (positive negative : Int) : Bool :=
  let equal : Int → Int → Bool
    | .ofNat first, .ofNat last => Nat.beq first last
    | .negSucc first, .negSucc last => Nat.beq first last
    | _, _ => false
  match read point with
  | none => false
  | some (plus, minus) => equal plus positive && equal minus negative

/-- Exact curvature signs for two opposite curvatures in one ray and an antipodal third normal. -/
private def regression : Bool :=
  hasCounts ⟨13 / 5, 0, 4 / 5⟩ 1 0 &&
  hasCounts ⟨-7 / 5, 0, 4 / 5⟩ (-1) 0 &&
  hasCounts ⟨-13 / 5, 0, -4 / 5⟩ 0 1

/-- Read the exact tangent Hessian entries and its original oriented ray signs at a retained torus preimage. -/
private def hessianRead (point : Vector3 Rational) (first second : Rational) : Bool :=
  let box := smallBox point
  match system.check box (candidate box point) with
  | .isolated saved =>
    let form := saved.hessianForm
    let entries := decide (form.matrix.a = first ∧ form.matrix.b = 0 ∧ form.matrix.d = second)
    let rays := match saved.orientation with
      | .positive _ =>
        let basis := saved.hessianBasis
        let read (index : Fin 4) := form.quadrance (basis.ray index)
        decide (0 < read 0 ∧ 0 < read 1 ∧ 0 < read 2 ∧ 0 < read 3)
      | .negative cofactor =>
        let basis := (saved.saddleRays cofactor).val
        let read (index : Fin 4) := form.quadrance (basis.ray index)
        decide (0 < read 0 ∧ read 1 < 0 ∧ 0 < read 2 ∧ read 3 < 0)
    entries && rays
  | _ => false

/-- Move an original circle parameter by the exact rational stereographic turn. -/
private def turn (point : UnitVertex) (time : Rational) : UnitVertex :=
  ⟨point.value * unitQuarterPoint time, by
    rw [Norm.Basic.normSq_mul, point.unit, unitQuarterPoint_unit]
    decide +kernel⟩

/-- Embed the exact longitude and profile in the same original polynomial level. -/
private def torusPoint (longitude profile : UnitVertex) :
    {point : Vector3 Rational // (Torus.equation radii).eval (spatialCoordinate point) = 0} :=
  ⟨Torus.position radii longitude profile, by
    rw [Torus.equation_eval]
    exact Torus.position_quartic radii longitude profile⟩

/-- The original negative longitude and inner profile give the retained saddle. -/
private def longitude : UnitVertex := ⟨⟨-1, 0⟩, by decide +kernel⟩

/-- The original rational profile has the height four fifths at the saddle. -/
private def profile : UnitVertex := ⟨⟨-3 / 5, 4 / 5⟩, by decide +kernel⟩

/-- Four actual torus points alternate profile and longitude displacements around the saddle. -/
private def fan (index : Fin 4) :
    {point : Vector3 Rational // (Torus.equation radii).eval (spatialCoordinate point) = 0} :=
  if index.val = 0 then torusPoint longitude (turn profile (1 / 4096))
  else if index.val = 1 then torusPoint (turn longitude (-1 / 4096)) profile
  else if index.val = 2 then torusPoint longitude (turn profile (-1 / 2048))
  else torusPoint (turn longitude (1 / 2048)) profile

/-- Read each original torus sample at the actual vertex of the checked four-corner fan. -/
private def fanPoint (vertex : Fin 6) : Vector3 Rational :=
  if vertex.val = 0 then (fan 3).val
  else if vertex.val = 1 then (fan 1).val
  else if vertex.val = 2 then (torusPoint longitude profile).val
  else if vertex.val = 3 then (fan 0).val
  else if vertex.val = 5 then (fan 2).val
  else (torusPoint ⟨1, Norm.Basic.normSq_one⟩ ⟨1, Norm.Basic.normSq_one⟩).val

/-- The actual checked cyclic corners of the four-ray fan read the four physical samples in order. -/
private def fanCorner (index : Fin 4) : Corner Octahedron.owner :=
  Corner.ofCode Octahedron.owner
    (if index.val = 0 then 1 else if index.val = 1 then 23 else if index.val = 2 then 13 else 11)

/-- Read the original projected displacement in the two tangent chart coordinates. -/
private def fanDirection (index : Fin 4) : Point Rational :=
  let center := fanPoint 2
  ⟨(fan index).val.t - center.t, (fan index).val.r - center.r⟩

/-- Match each actual chord to its original principal ray using the dominant horizontal displacement. -/
private def fanRadius (index : Fin 4) : Rational :=
  let direction := fanDirection index
  if index.val = 0 ∨ index.val = 2 then ratAbs direction.x else ratAbs direction.y

/-- Check the physical fan and pay every original chord's cubic and tangent corrections. -/
private def hasPaidSaddleFan : Bool :=
  let center := fanPoint 2
  let box := smallBox center
  let height := fun vertex => system.height (fanPoint vertex)
  match system.check box (candidate box center) with
  | .isolated saved =>
    if original : saved.point = center then
      match saved.orientation with
      | .negative negative =>
        let direction := fun index => scale (fanRadius index) ((saved.saddleRays negative).val.ray index)
        let bound := fun index => saved.heightErrorBound (fanPoint (fanCorner index).next.vertex) (direction index)
        let model := fun index => saved.heightFactor * saved.hessianForm.quadrance (direction index)
        let distinct := fun index : Fin (6 * 6) =>
          height (divNat index) = height (modNat index) → divNat index = modNat index
        let ready := fun index : Fin 4 => bound index < ratAbs (model index)
        match Check.check distinct, Check.check (fun index : Fin 4 => 0 < fanRadius index), Check.check ready with
        | .valid strict, .valid positive, .valid paid =>
          have strictHeight : Function.Injective height := by
            intro first last same
            have checked := strict (Fin.mkDivMod first last)
            change distinct (Fin.mkDivMod first last) at checked
            unfold distinct at checked
            rw [divNat_mkDivMod, modNat_mkDivMod] at checked
            exact checked same
          let index : { value : Int // value = sign (NormalEquations.cofactor saved.jet saved.point) } :=
            ⟨Octahedron.owner.heightIndex height 2,
              saved.heightIndex_eq_cofactorSign_of_saddleSamples negative (Octahedron.surface.links 2)
                (Octahedron.closed_links 2) fanPoint original.symm strictHeight fanCorner (by rfl) fanRadius
                positive paid⟩
          let ordered := fun first last => 0 < positionDeterminant (fanDirection first) (fanDirection last)
          let inside := fun index => (candidate box (fan index).val).isSome
          decide (index.val = -1 ∧ ordered 0 1 ∧ ordered 1 2 ∧ ordered 2 3 ∧ ordered 3 0 ∧
            0 < saved.heightCubicBound (fan 0).val ∧ 0 < saved.heightTangentError (fan 0).val (direction 0)) &&
            inside 0 && inside 1 && inside 2 && inside 3
        | _, _, _ => false
      | _ => false
    else false
  | _ => false

/-- The local torus leaf discovers its exact saddle before the mesh reports an unclaimed nonregular link.

The original box isolates only the local negative index. The complete
checked octahedral fan has other nonregular links, which remain visible
when this local scan is supplied as a whole mesh's census.
-/
private def reportsTorusSaddle : Bool := by
  let center := fanPoint 2
  let cell := smallBox center
  let partition : cell.Partition := .leaf cell
  let jacobian := PolynomialSystem.jacobian system.rows center
  let correction := jacobian.adjugate.scale (1 / jacobian.determinant)
  let scan := Census.NamedScan.inspect system partition fun index =>
    let original := partition.leaves.get index
    (candidate original center).map (PolynomialSystem.Contraction.Attempt.build system.rows original correction)
  cases scan.inspectHeight Octahedron.orders fanPoint with
  | unresolved _ _ => exact false
  | inspected _ result =>
    cases result with
    | vertex leaves _ entries vertex _ =>
      let zero : Fin partition.leaves.length := ⟨0, Nat.zero_lt_succ _⟩
      cases leaves.get zero with
      | star _ _ paid _ _ =>
        cases entries.get vertex with
        | irregular starts _ _ _ =>
          exact (paid.vertex.val == 2) && (vertex.val != 2) && starts.isEmpty
        | _ => exact false
      | _ => exact false
    | _ => exact false

/-- Require the expected signed observations on the original torus. -/
public def check : IO Unit := do
  unless regression do
    throw (IO.userError "The original torus normal-preimage census changed.")
  unless hessianRead ⟨13 / 5, 0, 4 / 5⟩ 65 (48 / 5) &&
      hessianRead ⟨-7 / 5, 0, 4 / 5⟩ 35 (-48 / 5) do
    throw (IO.userError "The original torus tangent Hessian or its rational ray signs changed.")
  unless hasPaidSaddleFan do
    throw (IO.userError "The actual torus saddle fan did not pay its original height approximation.")
  unless reportsTorusSaddle do
    throw (IO.userError "The torus census did not retain its local exact saddle and unclaimed link.")

end TestPurelib.Geometry.ImplicitGaussPreimages
