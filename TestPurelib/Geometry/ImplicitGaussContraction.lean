module

import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.Coordinate

import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Chart.Projective
import Purelib.Approximation.Gaussian.Observation.Cursor.Source
import Purelib.Approximation.CCL.Prefix.HalfPlane
import Purelib.Data.CCL.Encoding.Encoder.Blocks
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Degree
import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.Center
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Contraction.Continuation
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Height.Approximation
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.AreaGridFocusedCover
import Purelib.Geometry.Rational.Box.Content
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Fin.Check
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Geometry.Space.Sphere.Implicit
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Membership
import Purelib.NumberTheory.SquareClass.Rational.Nonsquare
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
import Purelib.Tactic.Ring

/-! A signed original sphere normal preimage specified by finite rational observations. -/

namespace TestPurelib.Geometry.ImplicitGaussContraction

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.GaussMap
open PolynomialSystem
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The first two coordinates of the original positive diagonal direction. -/
private def ray : Point Rational := ⟨1, 0⟩
/-- The three original polynomial conditions for this direction. -/
private def normal := NormalEquations.build Sphere.equation ray
/-- The initial rational observation inside the positive isolating box. -/
private def seed : Vector3 Rational := ⟨7 / 10, 0, 7 / 10⟩
/-- The same closed rational interval for both diagonal coordinates. -/
private def horizontal : Interval.Bounds := ⟨219 / 320, 229 / 320, by decide +kernel⟩
/-- The closed rational interval for the second coordinate. -/
private def transverse : Interval.Bounds := ⟨-1 / 64, 1 / 64, by decide +kernel⟩
/-- The original candidate root box in its retained coordinate order. -/
private def box : Box := ⟨Fin.cases horizontal (Fin.cases transverse (Fin.cases horizontal Fin.elim0))⟩

/-- The original starting observation belongs to the requested box. -/
private theorem seedInside : box.Contains (spatialCoordinate seed) := by
  intro axis
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> decide +kernel

/-- Precondition the original normal equation with the chosen rational inverse approximation. -/
private def attempt := Contraction.Attempt.build normal.rows box
  ⟨5 / 14, 0, 5 / 14, 1 / 4, 0, -1 / 4, 0, 1 / 2, 0⟩ ⟨seed, seedInside⟩

/-- An independent seed in the same sphere box gives the same finite-prefix coordinate as the signed preimage. -/
private def coordinateSeedAgreement (saved : NamedPreimage normal box) (requested : Rational)
    (seed : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (axis : Fin 3) :
    Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic.BitLaw ((saved.reading requested).channel axis)
      ((saved.certificate.toMap.start seed).channel axis) :=
  (saved.reading requested).coordinateLaw _ axis

/-- Check all original residuals at the requested rational tolerance. -/
private def pays (saved : NamedPreimage normal box) (requested : Rational) : Bool :=
  let result := evaluate normal.rows (saved.read requested).val
  decide (Fraction.abs result.t ≤ requested) && decide (Fraction.abs result.r ≤ requested) &&
    decide (Fraction.abs result.s ≤ requested)

open Purelib.Polynomial.Multivariate

/-- One retained sparse term of the original sphere polynomial. -/
private def monomial (x y z : Nat) (coefficient : Rational) : Term Rational 3 :=
  ⟨.cons x (.cons y (.cons z .nil)), coefficient⟩

/-- Read back the same original sparse terms. -/
private theorem sphereTerms : Sphere.equation.terms =
    [monomial 0 0 0 (-1), monomial 0 0 2 1, monomial 0 2 0 1, monomial 2 0 0 1] := (rfl)

/-- Each original derivative is twice the corresponding coordinate. -/
private theorem spherePartial (axis : Fin 3) (env : Fin 3 → Rational) :
    (Sphere.equation.coordinateDerivative axis).eval env = 2 * env axis := by
  rw [Sparse.eval_coordinateDerivative, sphereTerms]
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
  · have read : _ = [monomial 0 0 0 0, monomial 0 0 2 0, monomial 0 2 0 0,
        (⟨Monomial.atom 3 0, 2⟩ : Term Rational 3)] :=
      show [monomial 0 0 0 (-1), monomial 0 0 2 1, monomial 0 2 0 1, monomial 2 0 0 1].map
        (Term.coordinateDerivative 0) = _ from rfl
    rw [read]
    simp only [-eq_self, -iff_self, Terms.eval, Term.eval, Monomial.eval_atom]
    dsimp only [monomial]
    ring1
  · have read : _ = [monomial 0 0 0 0, monomial 0 0 2 0, (⟨Monomial.atom 3 1, 2⟩ : Term Rational 3),
        monomial 2 0 0 0] :=
      show [monomial 0 0 0 (-1), monomial 0 0 2 1, monomial 0 2 0 1, monomial 2 0 0 1].map
        (Term.coordinateDerivative 1) = _ from rfl
    rw [read]
    simp only [-eq_self, -iff_self, Terms.eval, Term.eval, Monomial.eval_atom]
    dsimp only [monomial]
    ring1
  · have read : _ = [monomial 0 0 0 0, (⟨Monomial.atom 3 2, 2⟩ : Term Rational 3), monomial 0 2 0 0,
        monomial 2 0 0 0] :=
      show [monomial 0 0 0 (-1), monomial 0 0 2 1, monomial 0 2 0 1, monomial 2 0 0 1].map
        (Term.coordinateDerivative 2) = _ from rfl
    rw [read]
    simp only [-eq_self, -iff_self, Terms.eval, Term.eval, Monomial.eval_atom]
    dsimp only [monomial]
    ring1

/-- No rational point on the original sphere realizes either of these two opposite normal rays. -/
private theorem no_exact_preimage (point : Vector3 Rational) : evaluate normal.rows point ≠ Vector3.zero := by
  intro zero
  rw [evaluate_eq] at zero
  have z0 := congrArg Vector3.t zero
  have z1 := congrArg Vector3.r zero
  have z2 := congrArg Vector3.s zero
  let env := spatialCoordinate point
  change normal.rows.t.eval env = (0 : Rational) at z0
  change normal.rows.r.eval env = (0 : Rational) at z1
  change normal.rows.s.eval env = (0 : Rational) at z2
  rw [normal.surface_eq, Sphere.equation_eval] at z0
  rw [normal.first_eq, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant, normal.pivot_eq,
    spherePartial, spherePartial] at z1
  rw [normal.second_eq, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant, normal.pivot_eq,
    spherePartial, spherePartial] at z2
  change (2 : Rational) * point.t - 1 * (2 * point.s) = 0 at z1
  change (2 : Rational) * point.r - 0 * (2 * point.s) = 0 at z2
  change point.t * point.t + point.r * point.r + point.s * point.s - 1 = 0 at z0
  have cancel (value : Rational) (zero : (2 : Rational) * value = 0) : value = 0 :=
    Fraction.mul_left_cancel_of_nonzero (by decide +kernel) (zero.trans (by ring1))
  have t : point.t = point.s := by
    have equal := cancel (point.t - point.s) ((show (2 : Rational) * (point.t - point.s) = _ by ring1).trans z1)
    calc
      point.t = (point.t - point.s) + point.s := by ring1
      _ = point.s := by rw [equal]; ring1
  have r : point.r = 0 := cancel point.r ((show (2 : Rational) * point.r = _ by ring1).trans z2)
  rw [t, r] at z0
  have normalized : (2 * point.s) ^ 2 = (2 : Rational) := by
    calc
      _ = 2 * (point.s * point.s + 0 * 0 + point.s * point.s - 1) + 2 := by ring1
      _ = 2 := by rw [z0]; ring1
  exact Purelib.NumberTheory.SquareClass.Rational.Nonsquare.square_ne_two _ normalized

namespace Diagonal

open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.List.Membership (getElem_of_mem)
open Purelib.Topology.Surface.Triangulation

/-- The exact rational stereographic sample near the original diagonal pole. -/
private def center : Vector3 Rational :=
  ⟨Fraction.Cast.fromInt 4684660 / Fraction.Cast.fromInt 6625109, 0,
    Fraction.Cast.fromInt 4684659 / Fraction.Cast.fromInt 6625109⟩

/-- Rotate four actual rational spherical directions into the local fan about the sampled center. -/
private def neighbor (horizontal : Bool) (time : Rational) : Vector3 Rational :=
  let denominator := 1 + time * time
  let offset := 2 * time / denominator
  let vertical := (1 - time * time) / denominator
  let x := if horizontal then offset else 0
  let y := if horizontal then 0 else offset
  ⟨center.t * vertical + center.s * x, y, center.s * vertical - center.t * x⟩

/-- Keep all the original physical octahedral vertices on the same sphere. -/
private def physical (vertex : Fin 6) : Vector3 Rational :=
  if vertex.val = 0 then center
  else if vertex.val = 1 then center.neg
  else if vertex.val = 2 then neighbor true (1 / 32)
  else if vertex.val = 3 then neighbor false (1 / 24)
  else if vertex.val = 4 then neighbor true (-1 / 20)
  else neighbor false (-1 / 16)

/-- Each original fan point solves the actual sparse unit-sphere equation. -/
private theorem onSphere : ∀ vertex : Fin 6,
    Sphere.equation.eval (spatialCoordinate (physical vertex)) = 0 := by
  have checked : ∀ vertex : Fin 6,
      (⟨spatialCoordinate (physical vertex) 0, spatialCoordinate (physical vertex) 1,
          spatialCoordinate (physical vertex) 2⟩ : Vector3 Rational).quadrance - 1 = 0 := by
    decide +kernel
  intro vertex
  exact (Sphere.equation_eval _).trans (checked vertex)

/-- The actual rational center lies in the original diagonal root's isolating box. -/
private theorem centerInside : box.Contains (spatialCoordinate (physical 0)) := by
  intro axis
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> decide +kernel

/-- The original shadow direction is the horizontal projection of each actual physical chord. -/
private def direction (corner : Corner Octahedron.owner) : Point Rational :=
  let endpoint := physical corner.next.vertex
  ⟨endpoint.t - center.t, endpoint.r - center.r⟩

/-- Read the original named positive index from the actual link of the rational near-center sample.

The receipt retains the proof that the original normal equations have
no rational root at this center and that the whole physical fan still
belongs to the original sphere.
-/
private def paidStar (name : NamedPreimage normal box) :
    Option {index : Int // evaluate normal.rows (physical 0) ≠ Vector3.zero ∧
      (∀ vertex : Fin 6, Sphere.equation.eval (spatialCoordinate (physical vertex)) = 0) ∧
      index = name.contribution true + name.contribution false} :=
  match NamedPreimage.HeightModel.inspect name (physical 0) centerInside with
  | .residual _ _ _ _ => none
  | .prepared model =>
    if orientation : name.orientationPositive = true then
      if definite : 0 < model.form.determinant then
        let height := fun vertex => normal.height (physical vertex)
        let distinct := fun index : Fin (6 * 6) =>
          height (divNat index) = height (modNat index) → divNat index = modNat index
        let order := Octahedron.orders 0
        let prepared := fun index : Fin order.corners.length =>
          let corner := order.corners.get index
          direction corner ≠ ⟨0, 0⟩ ∧ model.bound (physical corner.next.vertex) (direction corner) <
            Fraction.abs (model.factor * model.form.quadrance (direction corner))
        match FiniteCheck.check distinct, FiniteCheck.check prepared with
        | .valid strict, .valid paid =>
          have strictHeight : Function.Injective height := by
            intro first last same
            have checked := strict (Fin.mkDivMod first last)
            change distinct (Fin.mkDivMod first last) at checked
            unfold distinct at checked
            rw [divNat_mkDivMod, modNat_mkDivMod] at checked
            exact checked same
          have ready (corner : Corner Octahedron.owner) (member : corner ∈ order.corners) :
              direction corner ≠ ⟨0, 0⟩ ∧ model.bound (physical corner.next.vertex) (direction corner) <
                Fraction.abs (model.factor * model.form.quadrance (direction corner)) := by
            obtain ⟨index, bounded, same⟩ := getElem_of_mem member
            have actual := paid ⟨index, bounded⟩
            unfold prepared at actual
            change order.corners.get ⟨index, bounded⟩ = corner at same
            exact same ▸ actual
          let star := Census.Named.HeightStar.ofApproximateDefinite physical model (Octahedron.surface.links 0)
            (Octahedron.closed_links 0) strictHeight orientation definite direction
            (fun corner member => (ready corner member).1) (fun corner member => (ready corner member).2)
          some ⟨Octahedron.owner.heightIndex height star.vertex,
            no_exact_preimage _, onSphere, star.index_eq⟩
        | _, _ => none
      else none
    else none

end Diagonal

/-- Check the actual continued original equations and orientation at the center and four target corners. -/
private def checkContinuation (saved : NamedPreimage normal box) : IO Unit := do
  let continued := NamedPreimage.Continuation.prepare saved
  let target := continued.target
  let queries : List (Point Rational) :=
    [ray, ⟨target.xLower, target.yLower⟩, ⟨target.xLower, target.yUpper⟩,
      ⟨target.xUpper, target.yLower⟩, ⟨target.xUpper, target.yUpper⟩]
  unless decide (0 < continued.radius) do
    throw (IO.userError "the sphere continuation target has no width")
  for query in queries do
    if member : target.Contains ⟨query.x, query.y⟩ then
      let requested : Rational := 1 / 32
      let reading := continued.reading member requested
      let repeated := reading.request requested
      unless repeated.depth == reading.depth && repeated.point.val == reading.point.val do
        throw (IO.userError "repeating a paid sphere request changed the retained depth or point")
      match repeated.checkLow 1 2, repeated.checkLow 2 2 with
      | .common _, .outside .. => pure ()
      | _, _ => throw (IO.userError "the raw quarter-radius prefix classified a sphere coordinate incorrectly")
      let raw := repeated.canonicalPrefix 1 1
      unless raw.suffix == [false] do
        throw (IO.userError "the continued transverse sphere coordinate lost its canonical low header")
      let point := repeated.point.val
      let equations := continued.equations query
      let residual := evaluate equations.rows point
      let pivot := equations.pivot.eval (spatialCoordinate point)
      let determinant := (jacobian equations.rows point).determinant
      unless decide (Fraction.abs residual.t ≤ requested) && decide (Fraction.abs residual.r ≤ requested) &&
          decide (Fraction.abs residual.s ≤ requested) && decide (0 < pivot) && decide (0 < pivot * determinant) do
        throw (IO.userError "a continued sphere reading changed its original residual or orientation")
    else
      throw (IO.userError "the sphere continuation rejected its own target vertex")

namespace Axial

open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon

open Census (Named)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells cells_length)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.Topology.Surface.Triangulation

/-- The original unit sphere, viewed along its two axial normal rays. -/
private def normal := NormalEquations.build Sphere.equation ⟨0, 0⟩

/-- The original closed cube contains the entire sphere. -/
private def outer := Box.between (fun _ => -17 / 16) (fun _ => 17 / 16)

/-- Split the actual rational cell when its cut is strictly interior. -/
private def slice (box : Box) (axis : Fin 3) (atValue : Rational)
    (below : ∀ cut : Box.Cut box, Box.Partition cut.below)
    (above : ∀ cut : Box.Cut box, Box.Partition cut.above) : Box.Partition box :=
  if low : (box.axis axis).lower < atValue then
    if high : atValue < (box.axis axis).upper then
      let cut : Box.Cut box := ⟨axis, atValue, low, high⟩
      .split cut (below cut) (above cut)
    else .leaf box
  else .leaf box

/-- Isolate the two original poles using six cuts of the original cube. -/
private def partition : outer.Partition :=
  slice outer 0 (-1 / 16) (fun c => .leaf c.below) (fun left =>
    slice left.above 0 (1 / 16) (fun right =>
      slice right.below 1 (-1 / 16) (fun c => .leaf c.below) (fun front =>
        slice front.above 1 (1 / 16) (fun back =>
          slice back.below 2 (-15 / 16) (fun c => .leaf c.below) (fun bottom =>
            slice bottom.above 2 (15 / 16) (fun c => .leaf c.below) (fun c => .leaf c.above)))
          (fun c => .leaf c.above))) (fun c => .leaf c.above))

/-- Propose the actual pole only in the original leaf that contains it. -/
private def proposePole (rows : Vector3 (Purelib.Polynomial.Multivariate.Sparse Rational 3))
    (cell : Box) (z : Rational) : Option (PolynomialSystem.Contraction.Attempt rows cell) :=
  let point : Vector3 Rational := ⟨0, 0, z⟩
  let test (axis : Fin 3) := (cell.axis axis).Contains (spatialCoordinate point axis)
  if x : test 0 then if y : test 1 then if zInside : test 2 then
    let inverse : Matrix3 Rational := ⟨0, 0, z / 2, 1 / 2, 0, 0, 0, 1 / 2, 0⟩
    some (PolynomialSystem.Contraction.Attempt.build rows cell inverse ⟨point, by
      intro axis
      rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
      · exact x
      · exact y
      · exact zInside⟩)
  else none else none else none

/-- Resolve every original leaf using its actual equation and optional exact-pole seed. -/
private def scan := Census.NamedScan.inspect normal partition fun index =>
  let cell := partition.leaves.get index
  (proposePole normal.rows cell 1).orElse (fun _ => proposePole normal.rows cell (-1))

/-- The actual rational spherical poles and four cyclic, strictly separated near-equatorial points. -/
private def physical (vertex : Fin 6) : Vector3 Rational :=
  if vertex.val = 0 then ⟨0, 0, 1⟩
  else if vertex.val = 1 then ⟨0, 0, -1⟩
  else if vertex.val = 2 then ⟨255 / 257, 0, 32 / 257⟩
  else if vertex.val = 3 then ⟨0, 63 / 65, 16 / 65⟩
  else if vertex.val = 4 then ⟨-143 / 145, 0, -24 / 145⟩
  else ⟨0, -35 / 37, -12 / 37⟩

/-- Each original physical table entry lies on the actual sphere. -/
private theorem onSphere : ∀ vertex : Fin 6,
    Sphere.equation.eval (spatialCoordinate (physical vertex)) = 0 := by
  have checked : ∀ vertex : Fin 6,
      (⟨spatialCoordinate (physical vertex) 0, spatialCoordinate (physical vertex) 1,
          spatialCoordinate (physical vertex) 2⟩ : Vector3 Rational).quadrance - 1 = 0 := by
    decide +kernel
  intro vertex
  exact (Sphere.equation_eval _).trans (checked vertex)

/-- Check the actual two-anchor full chart weight against the rational third-turn reference. -/
private def checkNormalization : IO Unit := do
  let target : Purelib.Geometry.Rational.Box := ⟨-1, 1, -1, 1, by decide +kernel, by decide +kernel⟩
  let period := QuarterPeriod.Quadrature.build 2
  let normalized : {weight : Rational // Fraction.abs (weight - 1 / 3) ≤
      Named.DyadicGrid.normalizationAllowance target 3 period} :=
    ⟨Named.DyadicGrid.targetWeight 4 target period,
      Named.DyadicGrid.abs_targetWeight_sub_third_le target 3 period rfl rfl rfl rfl⟩
  unless Fraction.abs (normalized.val - 1 / 3) ≤ 1 / 16 do
    let value := s!"{normalized.val.num}/{normalized.val.den}"
    throw (IO.userError s!"the coarse full chart weight missed its reference: {value}")

/-- Check both actual inverse halves of each original axial-sphere leaf. -/
private def checkArea (census : Named normal partition)
    (height : Named.HeightReceipt census Octahedron.orders physical) : IO Unit := do
  let moved := Named.Continuation.prepare census
  let cell := moved.target
  let fits := Purelib.Geometry.Rational.Box.refines_refl cell
  let request : Rational := 1 / 32
  let positive : 0 < request := by decide +kernel
  match Named.CellBank.inspect moved cell fits request with
  | .unresolved _ index _ =>
    throw (IO.userError s!"the sphere inverse anchor left its named sheet at leaf {index.val}")
  | .ready bank =>
    let grid := QuarterPeriod.Quadrature.build 1
    let target := Named.CellBank.targetWeight cell grid
    let source := bank.fullTurns grid
    let cost := bank.fullTurnAllowance grid
    have paid : Fraction.abs (source - ((2 : Int) : Rational) * target) ≤ cost := by
      rw [← Octahedron.euler]
      exact bank.fullTurns_abs_sub_euler_le height Octahedron.surface grid positive
    let checked : {value : Rational // Fraction.abs (value - ((2 : Int) : Rational) * target) ≤ cost} :=
      ⟨source, paid⟩
    unless 0 < target ∧ 0 < checked.val ∧ Fraction.abs (checked.val - 2 * target) ≤ cost do
      throw (IO.userError "the actual axial sphere inverse fold did not pay its Euler-weighted target")
    let checked := Named.DyadicGrid.inspect Sphere.equation partition Octahedron.orders physical 0 cell
      (fun _ => ⟨0, 0⟩) (fun _ => request) fun _ index =>
        let leaf := partition.leaves.get index
        (proposePole normal.rows leaf 1).orElse (fun _ => proposePole normal.rows leaf (-1))
    let complete := checked.grid
    let missing := Named.DyadicGrid.inspect Sphere.equation partition Octahedron.orders physical 1 cell
      (fun _ => ⟨0, 0⟩) (fun _ => request) (fun _ _ => none)
    let omitted := missing.grid
    let first : Fin (cells 1 cell).length := ⟨0, (cells_length 1 cell).symm ▸ Nat.zero_lt_succ 3⟩
    let last : Fin (cells 1 cell).length := ⟨3, (cells_length 1 cell).symm ▸ Nat.lt_succ_self 3⟩
    match (missing.get first).outcome with
    | .census observed index _ =>
      match observed.get index with
      | .noProposal _ => unless index.val == 2 do
          throw (IO.userError "the omitted sphere rectangle changed its original unresolved leaf")
      | _ => throw (IO.userError "the omitted sphere rectangle lost its original proposal outcome")
    | _ => throw (IO.userError "the omitted sphere rectangle had a different obstruction")
    let atlas := Named.AtlasGrid.inspect Sphere.equation partition Octahedron.orders physical 0 cell
      (fun _ _ => ⟨0, 0⟩) (fun axis _ => if axis.val = 2 then request else 0) fun axis _ index =>
        let rotated := chartPartition axis partition
        let leaf := rotated.partition.leaves.get (rotated.leaf index)
        let rows := (NormalEquations.build (chartEquation axis Sphere.equation) ⟨0, 0⟩).rows
        (proposePole rows leaf 1).orElse (fun _ => proposePole rows leaf (-1))
    match ((atlas.get 0).get first).outcome, ((atlas.get 1).get first).outcome with
    | .request _, .request _ => pure ()
    | _, _ => throw (IO.userError "the omitted atlas axes lost their actual inverse requests")
    let projected := atlas.grid
    unless ((projected.get 2).get first).isSome && ((projected.get 2).get last).isSome do
      throw (IO.userError "the axial sphere atlas omitted an admitted original rectangle")
    let completeProof := complete.abs_sub_euler_le Octahedron.surface grid
    let omittedProof := omitted.abs_sub_euler_le Octahedron.surface grid
    let fold (depth : Nat) (saved : Named.DyadicGrid Sphere.equation partition Octahedron.orders physical depth cell)
        (paid : Fraction.abs (saved.source grid - (Octahedron.owner.eulerCharacteristic : Rational) *
          Named.DyadicGrid.targetWeight depth cell grid) ≤ saved.allowance grid) :=
      let reference := Named.DyadicGrid.targetWeight depth cell grid
      let result : {value : Rational // Fraction.abs (value - (Octahedron.owner.eulerCharacteristic : Rational) *
          reference) ≤ saved.allowance grid} := ⟨saved.source grid, paid⟩
      (result.val, reference, saved.allowance grid)
    let (kept, keptWeight, keptCost) := fold 0 complete completeProof
    let (skipped, skippedWeight, skippedCost) := fold 1 omitted omittedProof
    unless kept = source ∧ keptWeight = target ∧ keptCost = cost ∧ skipped = 0 ∧
        0 < skippedWeight ∧ 2 * skippedWeight ≤ skippedCost do
      throw (IO.userError "the sphere target grid failed to account for its refined omissions")

/-- Discover the physical stars and regular links of the original unit sphere census. -/
private def checkCounts : IO Unit := do
  match scan.inspectHeight Octahedron.orders physical with
  | .inspected resolved (.checked saved) =>
    let census : Named normal partition := ⟨scan, resolved⟩
    have euler := (saved.projectiveDegree_eq_euler Octahedron.surface).trans Octahedron.euler
    let count : {result : Int // result = 2} := ⟨_, euler⟩
    if balance : census.signedCount true = census.signedCount false then
      have twice := (saved.twice_orientedDegree_eq_euler Octahedron.surface balance).trans Octahedron.euler
      let oriented : {result : Int // result = 2} := ⟨_, twice⟩
      unless oriented.val = 2 do
        throw (IO.userError "the unit sphere's oriented Gauss degree was not one")
    else
      throw (IO.userError "the unit sphere's two oriented Gauss counts differed")
    unless census.signedCount true = 1 ∧ census.signedCount false = 1 ∧ count.val = 2 do
      throw (IO.userError "the two axial sphere names changed the original physical mesh Euler count")
    checkArea census saved
    checkNormalization
  | _ => throw (IO.userError "the axial sphere census did not certify its original physical links")

/-- Move the north pole to a nearby exact spherical point still inside its original named leaf. -/
private def nearby (vertex : Fin 6) : Vector3 Rational :=
  if vertex.val = 0 then ⟨128 / 4097, 0, 4095 / 4097⟩ else physical vertex

/-- An original named preimage lacking an exact physical center reports its original north leaf. -/
private def reportsMissing := match scan.inspectHeight Octahedron.orders nearby with
  | .inspected _ (.leaf leaves index _) =>
    match leaves.get index with
    | .noExactCenter _ _ _ => index.val == 4
    | _ => false
  | _ => false

/-- Omitting the exact seed retains the original first unresolved spatial leaf. -/
private def reportsUnresolved :=
  let original := Census.NamedScan.inspect normal partition (fun _ => none)
  match original.inspectHeight Octahedron.orders physical with
  | .unresolved index _ => index.val == 2
  | _ => false

/-- The original sphere atom admits physical index matching at a nonaxial dyadic midpoint. -/
private def checkIndexMatch : IO Unit := do
  let target : Purelib.Geometry.Rational.Box := ⟨-1, 1, -1, 1, by decide +kernel, by decide +kernel⟩
  match (cells 9 target).find? (fun cell => decide (cell.xLower = 0 ∧ cell.yLower = 0)) with
  | none => throw (IO.userError "expected the central positive dyadic sphere rectangle")
  | some cell =>
    let center := cell.midpoint
    let ray : Point Rational := ⟨center.re, center.im⟩
    let system := NormalEquations.build Sphere.equation ray
    let propose := fun index => (Contraction.CenterProposal.build system.rows (partition.leaves.get index)).attempt?
    let strict := Named.GridCell.inspect Sphere.equation partition Octahedron.orders physical cell ray (1 / 32) propose
    let matched :=
      Named.GridCell.inspect Sphere.equation partition Octahedron.orders physical cell ray (1 / 32) propose true
    match strict.outcome, matched.outcome with
    | .height _ (.leaf leaves index _) _, .ready census (.physical saved) _ _ _ =>
      match leaves.get index with
      | .noExactCenter _ _ _ =>
        let count : {total : Int // total = 2} := ⟨_, (saved.euler Octahedron.surface).trans Octahedron.euler⟩
        unless census.signedCount true = 1 ∧ census.signedCount false = 1 ∧ count.val = 2 do
          throw (IO.userError "physical index matching changed the original sphere count")
      | _ => throw (IO.userError "expected the strict check's original missing exact center")
    | _, _ => throw (IO.userError "the depth-nine sphere atom did not pass by physical index")
    let counted := Named.GridCell.inspect Sphere.equation partition Octahedron.orders physical
      cell ray (1 / 32) propose false true
    match counted.outcome with
    | .ready census (.independent (.leaf leaves index _) _ _) _ _ _ =>
      let .noExactCenter _ _ _ := leaves.get index
        | throw (IO.userError "the bounded cell lost its original physical assignment failure")
      unless census.signedCount true + census.signedCount false = 2 ∧ counted.entry.isSome do
        throw (IO.userError "the bounded half-triangle observations lost the independently counted sphere cell")
    | _ => throw (IO.userError "bounded corrections should complete the independently counted axial sphere cell")
    let emptyOwner : Stokes.Triangulation 0 0 := EdgeCancellation.triangulateFaces Fin.elim0
    let mismatch := Named.GridCell.inspect (owner := emptyOwner) Sphere.equation partition .nil Fin.elim0
      cell ray (1 / 32) propose true true
    match mismatch.outcome with
    | .countMismatch _ (.leaf leaves index _) _ signed euler _ _ _ =>
      let .noIndexMatch _ _ _ := leaves.get index
        | throw (IO.userError "the mismatch lost the empty mesh's original missing star")
      unless signed = 2 ∧ euler = 0 ∧ mismatch.entry.isNone do
        throw (IO.userError "the mismatching independent counts must retain 2 and 0 and omit the cell")
    | _ => throw (IO.userError "the axial sphere census must reject an unrelated mesh's count")
    let atlas := Named.AtlasGrid.inspectMidpoint Sphere.equation partition Octahedron.orders physical 0 cell
      (1 / 32) true
    let first : Fin (cells 1 cell).length := ⟨0, (cells_length 1 cell).symm ▸ Nat.zero_lt_succ 3⟩
    unless ((atlas.inspected.get 2).get first).entry.isSome do
      throw (IO.userError "the automatic sphere atlas lost its local axial index match")
    let probe := Named.AtlasGrid.inspectFocused Sphere.equation partition Octahedron.orders physical
      target 2 ray 9 (1 / 32) true
    let .inspected focused := probe
      | throw (IO.userError "the sphere focus did not belong to its original full chart")
    let .kept _ := focused.retry
      | throw (IO.userError "a checked original sphere direction should need no alternate")
    unless focused.entry.isSome do
      throw (IO.userError "the focused sphere cell did not retain its checked inverse anchors")
    let cover := focused.targetCover
    let period := QuarterPeriod.Quadrature.build 2
    let weight := Named.CellBank.targetWeight focused.targetCell.box period
    unless cover.depth = 9 ∧ cover.content = boxContent target ∧
        cover.omittedContent = boxContent target - boxContent focused.targetCell.box ∧
        cover.retainedWeight period = weight ∧ cover.countSource period = 2 * weight do
      throw (IO.userError "the mixed-depth sphere cover changed the accepted weight, count, or omitted area")

end Axial

/-- A physical direction with chart pivots of opposite signs. -/
private def transitionDirection : Vector3 Rational := ⟨-3 / 5, 0, 4 / 5⟩

/-- A strict rational neighbourhood of the exact positive sphere preimage. -/
private def transitionBox : Box :=
  Box.between (fun axis => spatialCoordinate transitionDirection axis - 1 / 64)
    (fun axis => spatialCoordinate transitionDirection axis + 1 / 64)

/-- Certify the same original singleton in either selected cyclic chart. -/
private def transitionCensus (axis : Fin 3) :
    Option (Census.Named (NormalEquations.buildOn axis Sphere.equation
      (Census.Named.Chart.project axis transitionDirection))
      (chartPartition axis (.leaf transitionBox)).partition) := do
  let partition := (chartPartition axis (.leaf transitionBox)).partition
  let system := NormalEquations.buildOn axis Sphere.equation (Census.Named.Chart.project axis transitionDirection)
  let scan := Census.NamedScan.inspect system partition fun index =>
    (Contraction.CenterProposal.build system.rows (partition.leaves.get index)).attempt?
  match scan.verify with
  | .valid complete => return ⟨scan, complete⟩
  | .invalid _ _ => none

open Purelib.Geometry.Projective
open Purelib.Data.CCL.Encoding.Encoder.Blocks (encodeBlocks)
open Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.Chart (Window)

/-- A rational chordal ball tested on every valid point within its stated radius. -/
private def disk (p : Line.GaussianLine) (hp : Line.Gaussian.Proj.HasNonzeroCoordinate p)
    (r : Rational) (hr : 0 ≤ r) : Chordal.Enclosure (fun q =>
      Line.Gaussian.Proj.HasNonzeroCoordinate q ∧ Chordal.Basic.chordalSq p q ≤ r) :=
  ⟨p, r, hp, hr, fun h => h.1, fun h => h.2⟩

/-- Both poles and the equator admit signed cyclic charts. An unpaid wall retains its original index. -/
private def checkProjectiveWindows : IO Unit := do
  let target : Purelib.Geometry.Rational.Box := ⟨-1, 1, -1, 1, by decide, by decide⟩
  let north := disk Line.Proj.omega Line.Gaussian.Proj.omega_hasNonzeroCoordinate (1/16) (by decide)
  let south := disk (Line.Proj.affine 0) (Line.Gaussian.Proj.affine_hasNonzeroCoordinate _) (1/16) (by decide)
  let east := disk (Line.Proj.affine 1) (Line.Gaussian.Proj.affine_hasNonzeroCoordinate _) (1/16) (by decide)
  let z : Window := ⟨2, true, target⟩
  let x : Window := ⟨0, true, target⟩
  match z.inspect north, ({z with positive := false} : Window).inspect south, x.inspect east, z.inspect east with
  | .inside _, .inside _, .inside _, .unresolved edge _ =>
    unless edge.val == 1 do throw (IO.userError "the rejected equatorial ray lost its right wall")
  | _, _, _, _ => throw (IO.userError "the polar or equatorial window chose the wrong oriented pivot")
  let fraction : Purelib.Data.GaussianInt.Fraction := ⟨⟨355, 0⟩, ⟨113, 0⟩, by decide⟩
  let encoded := encodeBlocks fraction (by decide)
  let enclosure := Purelib.Approximation.CCL.Prefix.chordalEnclosure encoded.realizes
  let broad : Purelib.Geometry.Rational.Box := ⟨-4, 4, -4, 4, by decide, by decide⟩
  let wideX := {x with target := broad}
  let wideZ := {z with target := broad}
  match wideX.inspect enclosure, wideZ.inspect enclosure with
  | .inside _, .inside _ => pure ()
  | _, _ => throw (IO.userError "the six-block cylinder lost its common first- and third-pivot window")

open Purelib.Approximation.Gaussian (Process)
open Purelib.Approximation.Gaussian.Observation
open Purelib.Data.CCL.Transducer (Machine)

/-- Read the same positive degree after a cyclic pivot change that reverses the pivot sign. -/
private def checkChartTransition : IO Unit := do
  let some source := transitionCensus 2
    | throw (IO.userError "the sphere preimage did not contract in the third-axis chart")
  let some target := transitionCensus 0
    | throw (IO.userError "the sphere preimage did not contract in the first-axis chart")
  let first := Census.Named.Chart.prepare 2 (Census.Named.Chart.project 2 transitionDirection) true source
  let last := Census.Named.Chart.prepare 0 (Census.Named.Chart.project 0 transitionDirection) false target
  let source := Process.exact (-3)
  let machine := Machine.initial source ()
  let initial := Machine.Snapshot.ofFrame (Purelib.Data.CCL.Progressive.Cursor.Image.Machine.Frame.ofMachine machine)
    (Machine.Grammar.initial_invariant _ _)
  let original := Cursor.Source.State.ofHistory (Machine.History.start initial)
  let target := min (first.window.requestRadius transitionDirection) (last.window.requestRadius transitionDirection)
  let .isTrue positive := (inferInstance : Decidable (0 < target))
    | throw (IO.userError "interior chart overlap has no positive chordal accuracy target")
  let refined := (Cursor.Source.request original (.enclosure target positive)).next
  unless refined.sourceCalls == original.sourceCalls + 3 &&
      decide (refined.reply.cursor.emitted = original.reply.cursor.emitted) do
    throw (IO.userError "the shared normal request changed its prefix or source-call count")
  let recording := Cursor.Source.Recording.start refined
  let .admitted shared := Census.Named.Chart.Overlap.inspectEnclosure first last recording.current.chordalEnclosure
    | throw (IO.userError "the productive sphere reading failed a window of the original continued census")
  let exactCursor := Machine.Semantics.Basic.ExactCursor.initial source ()
  let admission := recording.admission exactCursor
  have current : admission.current = recording.current.reply := recording.admit_current exactCursor
  let overlap := (shared (point := Line.Proj.affine admission.point)
    ⟨current ▸ admission.currentCandidate, Line.Gaussian.Proj.affine_hasNonzeroCoordinate _⟩).val
  let leafChecks := overlap.inspect (1 / 128)
  match overlap.verify leafChecks with
  | .invalid _ _ => throw (IO.userError "the actual cyclic chart comparison was unresolved")
  | .valid checked =>
    let path : Census.Named.Chart.Path first last := .step .nil overlap leafChecks checked
    let after : {count : Int // first.degree = count} := ⟨last.degree, path.degree_eq⟩
    match after.val with
    | .ofNat 1 => pure ()
    | _ => throw (IO.userError "changing the chart pivot changed the signed sphere count")

/-- Run the exact signed contraction at the original diagonal sphere direction. -/
public def check : IO Unit := do
  match NamedCheck.check (system := normal) attempt with
  | .admitted saved _ =>
    match saved.contribution true, saved.contribution false with
    | .ofNat 1, .ofNat 0 => pure ()
    | _, _ => throw (IO.userError "The sphere normal orientation changed.")
    unless pays saved (1 / 16) && pays saved (1 / 32) do
      throw (IO.userError "the original sphere residual exceeded the requested bound")
    checkContinuation saved
    match Diagonal.paidStar saved with
    | some certified =>
      match certified.val with
      | .ofNat 1 => pure ()
      | _ => throw (IO.userError "The paid diagonal near-center changed its named positive height index.")
    | none => throw (IO.userError "The actual rational fan did not pay the nonrational diagonal sphere preimage.")
    Axial.checkCounts
    checkProjectiveWindows
    checkChartTransition
    Axial.checkIndexMatch
    unless Axial.reportsMissing && Axial.reportsUnresolved do
      throw (IO.userError "The sphere height inspection changed its original leaf diagnostics.")
  | .contraction _ _ => throw (IO.userError "no verified sphere contraction")
  | .boundary _ _ _ => throw (IO.userError "sphere correction image reached the box boundary")
  | .pivot _ _ _ => throw (IO.userError "sphere pivot sign unresolved")
  | .determinant _ _ _ _ _ => throw (IO.userError "sphere original Jacobian sign unresolved")

end TestPurelib.Geometry.ImplicitGaussContraction
