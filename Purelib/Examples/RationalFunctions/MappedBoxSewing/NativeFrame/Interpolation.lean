module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersCore

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine

import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Polynomial.Multivariate.Rational.Bounds
public import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Polynomial.Dense.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation

open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct)
open Traces.Sources.Chords.Anchors
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.LinearAlgebra.Coordinates2
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- The original physical side or corner retains its same full two-coordinate polynomial parent. -/
public abbrev physicalCoordinates (kind : Bool) (side : Fin 4) : VectorData (Sparse Rational 2) 2 :=
  Bool.casesOn kind (Jacobian.Boundary.sideCoordinates side) ((Jacobian.Corner.fields.get side).coordinates)

/-- Read the same original nontrivial face constant once before the genuinely missing coordinate products. -/
public def phase : Pair Rational 1 := phaseFactors.get 0

/-- Retain the four unchanged coordinate parents and construct only the four genuinely missing face products once. -/
@[expose] public def coordinateRows :
    VectorData (VectorData (Sparse Rational 2) 2) 4 × VectorData (VectorData (Sparse Rational 2) 2) 4 :=
  (.cons (physicalCoordinates false 0) (.cons (physicalCoordinates false 1)
    (.cons (Grid.multiply phase (physicalCoordinates false 2 0) (physicalCoordinates false 2 1))
      (.cons (Grid.multiply phase (physicalCoordinates false 3 0) (physicalCoordinates false 3 1)) .nil))),
   .cons (physicalCoordinates true 0) (.cons (physicalCoordinates true 1)
    (.cons (Grid.multiply phase (physicalCoordinates true 2 0) (physicalCoordinates true 2 1))
      (.cons (Grid.multiply phase (physicalCoordinates true 3 0) (physicalCoordinates true 3 1)) .nil))))

/-- Read the same completed coordinate bank at its original side/corner occurrence. -/
@[expose] public def coordinates (kind : Bool) (side : Fin 4) : VectorData (Sparse Rational 2) 2 :=
  let actual : VectorData (VectorData (Sparse Rational 2) 2) 4 :=
    Bool.casesOn kind coordinateRows.1 coordinateRows.2
  actual.get side

/-- The second actual face keeps its genuine identity complex factor, derived from the retained phase cache. -/
public theorem phase_one : phaseFactors.get (1 : Fin 2) = (⟨1, 0⟩ : Pair Rational 1) :=
  (NativeFrame.phase_value 1).trans (by decide)

/-- Every coordinate image is the genuine constant face action on its same retained entire physical grid. -/
private theorem image_value (kind : Bool) (side : Fin 4) (point : Canonical) :
    Grid.image (coordinates kind side 0) (coordinates kind side 1) point =
      let original := Grid.image (physicalCoordinates kind side 0) (physicalCoordinates kind side 1) point
      let factor := phaseFactors.get (Source.face side)
      (⟨factor.re * original.x - factor.im * original.y,
        factor.im * original.x + factor.re * original.y⟩ : Point Rational) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals cases kind
  all_goals rewrite [Endpoints.face_value]
  all_goals dsimp only [coordinates, coordinateRows, physicalCoordinates, phase, VectorData.get]
  all_goals first
    | exact Grid.multiply_value _ _ _ _
    | rewrite [phase_one]; apply Point.ext <;> dsimp only <;> ring1

/-- The whole same cleared native image inherits its original physical image floor with the actual face norm. -/
private theorem image_floor (kind : Bool) (side : Fin 4) :
    Grid.ImageFloor (coordinates kind side 0) (coordinates kind side 1) Box.unit
      (((phaseFactors.get (Source.face side)).re ^ 2 + (phaseFactors.get (Source.face side)).im ^ 2) *
        Connectors.floor kind side) := by
  have original : Grid.ImageFloor (physicalCoordinates kind side 0) (physicalCoordinates kind side 1)
      Box.unit (Connectors.floor kind side) := by
    cases kind
    · exact side_image_floor side
    · exact corner_image_floor side
  have multiplied := Grid.multiply_floor (phaseFactors.get (Source.face side))
    (physicalCoordinates kind side 0) (physicalCoordinates kind side 1) Box.unit (Connectors.floor kind side) original
  intro point inside
  have value := image_value kind side point
  have readback := Grid.multiply_value (phaseFactors.get (Source.face side))
    (physicalCoordinates kind side 0) (physicalCoordinates kind side 1) point
  have same := value.trans readback.symm
  exact (multiplied point inside).trans_eq (congrArg
    (fun image : Point Rational => image.x ^ 2 + image.y ^ 2) same.symm)

/-- Read the same scalar complex coordinates without changing their original parameter-one values. -/
public abbrev pair (value : Canonical) : Pair Rational 1 := ⟨value.re, value.im⟩

/-- The actual canonical and original parameter-one pair products have the same two complete scalar coordinates. -/
private theorem pair_product (first last : Canonical) : pair (first * last) = pair first * pair last := by
  apply Pair.ext
  all_goals dsimp only [pair, Canonical.mul_re, Canonical.mul_im, Pair.mul_re, Pair.mul_im]
  ring1

/-- Read the actual phase-multiplied coordinate image at the same two physical interpolation parameters. -/
public abbrev point (kind : Bool) (side : Fin 4) (parameters : Canonical) : Pair Rational 1 :=
  let image := Grid.image (coordinates kind side 0) (coordinates kind side 1) parameters
  ⟨image.x, image.y⟩

/-- The complete complex image is the true face product on its same original two-parameter grid. -/
public theorem point_value (kind : Bool) (side : Fin 4) (parameters : Canonical) :
    point kind side parameters = phaseFactors.get (Source.face side) *
      (let image := Grid.image (physicalCoordinates kind side 0) (physicalCoordinates kind side 1) parameters
       (⟨image.x, image.y⟩ : Pair Rational 1)) := by
  have actual := congrArg (fun image : Point Rational => (⟨image.x, image.y⟩ : Pair Rational 1))
    (image_value kind side parameters)
  apply actual.trans
  apply Pair.ext
  all_goals dsimp only [Pair.mul_re, Pair.mul_im]
  all_goals ring1

/-- Retain the actual original positive denominator square on the same terminal physical-side restriction. -/
public abbrev sideSquare (side : Fin 4) (time : Rational) : Rational :=
  (Tangent.contractions.get side).source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2

/-- The retained genuine denominator bound pays the same whole terminal-side clearing factor. -/
public theorem side_square_positive (side : Fin 4) (time : Rational) : 0 < sideSquare side time :=
  (show (0 : Rational) < 1 by decide).trans_le (Tangent.denominator_squared side ⟨1, time⟩)

/-- The terminal native grid restriction is the same entire native curve with its true positive clearing square. -/
public theorem side_terminal (side : Fin 4) (time : Rational) :
    point false side (⟨1, time⟩ : Canonical) =
      Pair.scale (sideSquare side time) (pair ((Source.curves.get side).point time)) := by
  let actualImage : Point Rational := Point.Vector.transform
    (Matrix.RationalFunctions.eval (Point.environment ((sourcePreparations.get side).chartPoint time))
      slopeExpressions.jacobian) ((sourcePreparations.get side).chartTangent time)
  have physical := (PhysicalSources.image false side time).symm.trans (PhysicalSources.tangent_value side time)
  let oldImage : Point Rational := Grid.image (physicalCoordinates false side 0)
    (physicalCoordinates false side 1) (⟨1, time⟩ : Canonical)
  change (⟨oldImage.x, oldImage.y⟩ : Pair Rational 1) =
    Pair.scale (sideSquare side time) (⟨actualImage.x, actualImage.y⟩ : Pair Rational 1) at physical
  have native := congrArg pair (Source.point_value side time)
  change pair ((Source.curves.get side).point time) =
    pair (Source.factors.get (Source.face side) * (⟨actualImage.x, actualImage.y⟩ : Canonical)) at native
  have reading := native.trans (pair_product _ _)
  dsimp only [pair] at reading
  rewrite [Source.factor_original] at reading
  exact (point_value false side (⟨1, time⟩ : Canonical)).trans
    ((congrArg (fun original : Pair Rational 1 => phaseFactors.get (Source.face side) * original) physical).trans
      ((Pair.mul_scale _ _ _).trans (congrArg (Pair.scale (sideSquare side time)) reading.symm)))

/-- The same old whole-corner grid is its genuinely retained affine Jacobian-ray curve at every parameter. -/
private theorem physical_corner_terminal (side : Fin 4) (time : Rational) :
    (let image := Grid.image (physicalCoordinates true side 0) (physicalCoordinates true side 1)
      (⟨1, time⟩ : Canonical)
     (⟨image.x, image.y⟩ : Pair Rational 1)) =
      pair ((PhysicalSources.Affine.curves.get side).point time) := by
  have actual := (PhysicalSources.image true side time).symm.trans
    ((PhysicalSources.value true side time).trans (PhysicalSources.Affine.corner_values side time))
  rewrite [DensePolynomial.eval_constant] at actual
  have original := ((PhysicalSources.Affine.preparations.get side).cast_position
    (PhysicalSources.Affine.curve_original side) 1 time).symm.trans (PhysicalSources.Affine.position side time)
  change pair ((PhysicalSources.Affine.curves.get side).point time) =
    Path.value (PhysicalSources.Affine.edge side) (1 : Rational) time at original
  exact actual.trans ((Pair.scale_one _).trans original.symm)

/-- The actual native corner is the same retained physical line under its genuine nontrivial face phase. -/
private theorem corner_terminal (side : Fin 4) (time : Rational) :
    point true side (⟨1, time⟩ : Canonical) = pair ((Corners.curves.get side).point time) := by
  have native := congrArg pair (Corners.point_scaled side time)
  have reading := native.trans (pair_product _ _)
  dsimp only [pair] at reading
  rewrite [Source.factor_original] at reading
  exact (point_value true side (⟨1, time⟩ : Canonical)).trans
    ((congrArg (fun original : Pair Rational 1 => phaseFactors.get (Source.face side) * original)
      (physical_corner_terminal side time)).trans reading.symm)

/-- The original nontrivial face multiplier has its actual positive squared norm. -/
private theorem phase_norm_positive : 0 < phase.re ^ 2 + phase.im ^ 2 := by
  have actual := (NativeFrame.phase_value 0).trans (by decide :
    (if (0 : Fin 2).val = 0 then (⟨1, -2⟩ : Pair Rational 1) else ⟨1, 0⟩) = ⟨1, -2⟩)
  change 0 < (phaseFactors.get 0).re ^ 2 + (phaseFactors.get 0).im ^ 2
  rewrite [actual]
  decide

/-- Read the old image payment on the identity face and the genuine norm-scaled payment on the other face. -/
public abbrev payment (kind : Bool) (side : Fin 4) : Rational :=
  (VectorData.cons (Connectors.floor kind 0) (.cons (Connectors.floor kind 1)
    (.cons ((phase.re ^ 2 + phase.im ^ 2) * Connectors.floor kind 2)
      (.cons ((phase.re ^ 2 + phase.im ^ 2) * Connectors.floor kind 3) .nil)))).get side

/-- The retained payment is exactly the norm action on the same original floor. -/
private theorem payment_original (kind : Bool) (side : Fin 4) : payment kind side =
    ((phaseFactors.get (Source.face side)).re ^ 2 + (phaseFactors.get (Source.face side)).im ^ 2) *
      Connectors.floor kind side := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals rewrite [Endpoints.face_value]
  all_goals dsimp only [payment, phase, VectorData.get]
  all_goals (rewrite [phase_one]; ring1)

/-- Each genuine grid keeps its true strictly positive image payment. -/
private theorem payment_positive (kind : Bool) (side : Fin 4) : 0 < payment kind side := by
  have original (index : Fin 4) : 0 < Connectors.floor kind index := by
    cases kind
    · exact Jacobian.floor_positive
    · exact corner_floor_positive index
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact original 0
  · exact original 1
  · exact mul_pos_direct phase_norm_positive (original 2)
  · exact mul_pos_direct phase_norm_positive (original 3)

/-- The actual same phase-coordinate image pays its indexed whole-grid floor. -/
private theorem paid_image (kind : Bool) (side : Fin 4) : Grid.ImageFloor
    (coordinates kind side 0) (coordinates kind side 1) Box.unit (payment kind side) := by
  rewrite [payment_original]
  exact image_floor kind side

/-- Build only the genuinely missing two coefficient bounds for one supplied new phase-coordinate row. -/
public def missingBounds (kind : Bool) (side : Fin 4) : Horner × Horner :=
  (Sparse.Bounds.bounds (coordinates kind side 0) Box.unit.normSqBound,
   Sparse.Bounds.bounds (coordinates kind side 1) Box.unit.normSqBound)

/-- The four old Horner pairs are retained and the four missing phase pairs are built once outside selectors. -/
@[expose] public def coefficientRows : VectorData (Horner × Horner) 4 × VectorData (Horner × Horner) 4 :=
  (.cons (Connectors.horizontalBounds false 0, Connectors.verticalBounds false 0)
    (.cons (Connectors.horizontalBounds false 1, Connectors.verticalBounds false 1)
      (.cons (missingBounds false 2) (.cons (missingBounds false 3) .nil))),
   .cons (Connectors.horizontalBounds true 0, Connectors.verticalBounds true 0)
    (.cons (Connectors.horizontalBounds true 1, Connectors.verticalBounds true 1)
      (.cons (missingBounds true 2) (.cons (missingBounds true 3) .nil))))

/-- Read the saved complete Horner pair without a coefficient factory in the indexed callback. -/
public abbrev coefficientBounds (kind : Bool) (side : Fin 4) : Horner × Horner :=
  let actual : VectorData (Horner × Horner) 4 := Bool.casesOn kind coefficientRows.1 coefficientRows.2
  actual.get side

/-- The indexed prepared-grid type keeps its genuine coordinate, coefficient and paid-floor parents. -/
public abbrev Prepared (kind : Bool) (side : Fin 4) :=
  {actual : Grid.Prepared Box.unit (coordinates kind side 0) (coordinates kind side 1)
    (coefficientBounds kind side).1 (coefficientBounds kind side).2 (payment kind side) //
      Grid.CanonicalVertices actual}

/-- Each saved coefficient bank has the exact original horizontal and vertical polynomial indices. -/
private theorem coefficient_original (kind : Bool) (side : Fin 4) :
    (coefficientBounds kind side).1 = Sparse.Bounds.bounds (coordinates kind side 0) Box.unit.normSqBound ∧
    (coefficientBounds kind side).2 = Sparse.Bounds.bounds (coordinates kind side 1) Box.unit.normSqBound := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals cases kind
  all_goals first
    | exact ⟨(Jacobian.contractions.get 0).horizontal_original, (Jacobian.contractions.get 0).vertical_original⟩
    | exact ⟨(Tangent.contractions.get 1).horizontal_original, (Tangent.contractions.get 1).vertical_original⟩
    | exact ⟨(Corner.fields.get 0).horizontal_original, (Corner.fields.get 0).vertical_original⟩
    | exact ⟨(Corner.fields.get 1).horizontal_original, (Corner.fields.get 1).vertical_original⟩
    | exact ⟨rfl, rfl⟩

/-- Construct one genuinely missing phase-grid leaf bank from its same saved Horner pair and image payment. -/
private def missingPrepared (kind : Bool) (side : Fin 4) : Prepared kind side :=
  let actual := Grid.ofBounds Box.unit (coordinates kind side 0) (coordinates kind side 1)
    (coefficientBounds kind side).1 (coefficientBounds kind side).2
    (coefficient_original kind side).1 (coefficient_original kind side).2
    (payment kind side) (payment_positive kind side) (paid_image kind side)
  ⟨actual, Grid.ofBounds_vertices Box.unit (coordinates kind side 0) (coordinates kind side 1)
    (coefficientBounds kind side).1 (coefficientBounds kind side).2
    (coefficient_original kind side).1 (coefficient_original kind side).2
    (payment kind side) (payment_positive kind side) (paid_image kind side)⟩

/-- Retain the four genuine new phase preparations once before exposing any occurrence selector. -/
public def missingPreparations : Prepared false 2 × Prepared false 3 × Prepared true 2 × Prepared true 3 :=
  ⟨missingPrepared false 2, missingPrepared false 3, missingPrepared true 2, missingPrepared true 3⟩

/-- Read each complete old identity-face preparation or the corresponding saved new phase preparation. -/
@[expose] public def prepared (kind : Bool) (side : Fin 4) : Prepared kind side :=
  Bool.casesOn (motive := fun kind => Prepared kind side) kind
    (Fin.cases (motive := Prepared false) (sidePrepared 0)
      (fun rest => Fin.cases (motive := fun rest => Prepared false rest.succ) (sidePrepared 1)
        (fun final => Fin.cases (motive := fun final => Prepared false final.succ.succ) missingPreparations.1
          (fun last => Fin.cases (motive := fun last => Prepared false last.succ.succ.succ)
            missingPreparations.2.1 (fun empty => Fin.elim0 empty) last) final) rest) side)
    (Fin.cases (motive := Prepared true) (Corner.prepared.get 0)
      (fun rest => Fin.cases (motive := fun rest => Prepared true rest.succ) (Corner.prepared.get 1)
        (fun final => Fin.cases (motive := fun final => Prepared true final.succ.succ) missingPreparations.2.2.1
          (fun last => Fin.cases (motive := fun last => Prepared true last.succ.succ.succ)
            missingPreparations.2.2.2 (fun empty => Fin.elim0 empty) last) final) rest) side)

/-- The retained grid view projects its exact once-completed preparation. -/
public abbrev grid (kind : Bool) (side : Fin 4) := (prepared kind side).val

/-- Fill precisely the four genuinely new phase grids once, retaining their original prepared parents. -/
public def missingFillings : Grid.Filled (grid false 2) × Grid.Filled (grid false 3) ×
    Grid.Filled (grid true 2) × Grid.Filled (grid true 3) :=
  ⟨Grid.fill (grid false 2) Cycle.proper, Grid.fill (grid false 3) Cycle.proper,
   Grid.fill (grid true 2) Cycle.proper, Grid.fill (grid true 3) Cycle.proper⟩

/-- Each filling selector retains either the complete old payload or its genuine saved phase-grid filling. -/
@[expose] public def filling (kind : Bool) (side : Fin 4) : Grid.Filled (grid kind side) :=
  Bool.casesOn (motive := fun kind => Grid.Filled (grid kind side)) kind
    (Fin.cases (motive := fun side => Grid.Filled (grid false side)) (sideFillings.get 0)
      (fun rest => Fin.cases (motive := fun rest => Grid.Filled (grid false rest.succ)) (sideFillings.get 1)
        (fun final => Fin.cases (motive := fun final => Grid.Filled (grid false final.succ.succ)) missingFillings.1
          (fun last => Fin.cases (motive := fun last => Grid.Filled (grid false last.succ.succ.succ))
            missingFillings.2.1 (fun empty => Fin.elim0 empty) last) final) rest) side)
    (Fin.cases (motive := fun side => Grid.Filled (grid true side)) (cornerFillings.get 0)
      (fun rest => Fin.cases (motive := fun rest => Grid.Filled (grid true rest.succ)) (cornerFillings.get 1)
        (fun final => Fin.cases (motive := fun final => Grid.Filled (grid true final.succ.succ)) missingFillings.2.2.1
          (fun last => Fin.cases (motive := fun last => Grid.Filled (grid true last.succ.succ.succ))
            missingFillings.2.2.2 (fun empty => Fin.elim0 empty) last) final) rest) side)

/-- Materialize only the four missing phase-grid whole-side comparisons and their own raw reversals once. -/
public def missingWholes : Grid.WholeSides (coordinates false 2 0) (coordinates false 2 1) Box.unit ×
    Grid.WholeSides (coordinates false 3 0) (coordinates false 3 1) Box.unit ×
    Grid.WholeSides (coordinates true 2 0) (coordinates true 2 1) Box.unit ×
    Grid.WholeSides (coordinates true 3 0) (coordinates true 3 1) Box.unit :=
  ⟨Grid.WholeSides.prepare (coordinates false 2 0) (coordinates false 2 1) Box.unit
      (payment false 2) (payment_positive false 2) (paid_image false 2),
   Grid.WholeSides.prepare (coordinates false 3 0) (coordinates false 3 1) Box.unit
      (payment false 3) (payment_positive false 3) (paid_image false 3),
   Grid.WholeSides.prepare (coordinates true 2 0) (coordinates true 2 1) Box.unit
      (payment true 2) (payment_positive true 2) (paid_image true 2),
   Grid.WholeSides.prepare (coordinates true 3 0) (coordinates true 3 1) Box.unit
      (payment true 3) (payment_positive true 3) (paid_image true 3)⟩

/-- Read each old identity-face scan tuple or its complete once-built nontrivial phase tuple. -/
@[expose] public def whole (kind : Bool) (side : Fin 4) :
    Grid.WholeSides (coordinates kind side 0) (coordinates kind side 1) Box.unit :=
  Bool.casesOn (motive := fun kind => Grid.WholeSides (coordinates kind side 0) (coordinates kind side 1) Box.unit) kind
    (Fin.cases (motive := fun side => Grid.WholeSides (coordinates false side 0) (coordinates false side 1) Box.unit)
      (sideWhole.get 0)
      (fun rest => Fin.cases (motive := fun rest => Grid.WholeSides
          (coordinates false rest.succ 0) (coordinates false rest.succ 1) Box.unit) (sideWhole.get 1)
        (fun final => Fin.cases (motive := fun final => Grid.WholeSides
            (coordinates false final.succ.succ 0) (coordinates false final.succ.succ 1) Box.unit) missingWholes.1
          (fun last => Fin.cases (motive := fun last => Grid.WholeSides
              (coordinates false last.succ.succ.succ 0) (coordinates false last.succ.succ.succ 1) Box.unit)
            missingWholes.2.1 (fun empty => Fin.elim0 empty) last) final) rest) side)
    (Fin.cases (motive := fun side => Grid.WholeSides (coordinates true side 0) (coordinates true side 1) Box.unit)
      (cornerWhole.get 0)
      (fun rest => Fin.cases (motive := fun rest => Grid.WholeSides
          (coordinates true rest.succ 0) (coordinates true rest.succ 1) Box.unit) (cornerWhole.get 1)
        (fun final => Fin.cases (motive := fun final => Grid.WholeSides
            (coordinates true final.succ.succ 0) (coordinates true final.succ.succ 1) Box.unit) missingWholes.2.2.1
          (fun last => Fin.cases (motive := fun last => Grid.WholeSides
              (coordinates true last.succ.succ.succ 0) (coordinates true last.succ.succ.succ 1) Box.unit)
            missingWholes.2.2.2 (fun empty => Fin.elim0 empty) last) final) rest) side)

/-- The four identity-face preparations retain their complete original values. -/
private theorem identity_preparations : HEq (prepared false 0) (sidePrepared 0) ∧
    HEq (prepared false 1) (sidePrepared 1) ∧ HEq (prepared true 0) (Corner.prepared.get 0) ∧
    HEq (prepared true 1) (Corner.prepared.get 1) := ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The four identity-face fillings retain all original meshes, paths and comparison tuples. -/
private theorem identity_fillings : HEq (filling false 0) (sideFillings.get 0) ∧
    HEq (filling false 1) (sideFillings.get 1) ∧ HEq (filling true 0) (cornerFillings.get 0) ∧
    HEq (filling true 1) (cornerFillings.get 1) := ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The four identity-face whole-side banks retain their original independent scans and raw reversals. -/
private theorem identity_wholes : HEq (whole false 0) (sideWhole.get 0) ∧
    HEq (whole false 1) (sideWhole.get 1) ∧ HEq (whole true 0) (cornerWhole.get 0) ∧
    HEq (whole true 1) (cornerWhole.get 1) := ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The exact saved lower connector reads its same full two-parameter phase-coordinate image. -/
public theorem bottom_value (kind : Bool) (side : Fin 4) (time : Rational) :
    Path.value ((whole kind side).edges 0) (1 : Rational) time = point kind side (⟨time, 0⟩ : Canonical) := by
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [Grid.WholeSides.value, parameters.1, parameters.2.1, Cycle.bottom_parameter]
  rfl

/-- The reflected upper connector reads the same retained entire phase-coordinate image. -/
public theorem top_value (kind : Bool) (side : Fin 4) (time : Rational) :
    Path.value ((whole kind side).edges 2) (1 : Rational) (1 - time) = point kind side (⟨time, 1⟩ : Canonical) := by
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [Grid.WholeSides.value, parameters.2.2.2.2.1, parameters.2.2.2.2.2.1, Cycle.reflected_top_parameter]
  rfl

/-- The actual unit right-edge interpolation retains its complete rational source parameter. -/
public theorem right_parameter (time : Rational) :
    Affine.line (⟨1, 0⟩ : Canonical) ((⟨1, 1⟩ : Canonical) - ⟨1, 0⟩) time = ⟨1, time⟩ := by
  apply Canonical.ext
  · change 1 + (time * (1 - 1) - 0 * (1 - 0)) = 1
    ring1
  · change 0 + (time * (1 - 0) + 0 * (1 - 1)) = time
    ring1

/-- The complete retained right edge reads the actual native terminal curve with its positive clearing square. -/
public theorem side_right (side : Fin 4) (time : Rational) :
    Path.value ((whole false side).edges 1) (1 : Rational) time =
      Pair.scale (sideSquare side time) (pair ((Source.curves.get side).point time)) := by
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [Grid.WholeSides.value, parameters.2.2.1, parameters.2.2.2.1, right_parameter]
  change point false side (⟨1, time⟩ : Canonical) = _
  exact side_terminal side time

/-- The complete retained right corner edge is the same full native phase-scaled corner curve. -/
public theorem corner_right (side : Fin 4) (time : Rational) :
    Path.value ((whole true side).edges 1) (1 : Rational) time = pair ((Corners.curves.get side).point time) := by
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [Grid.WholeSides.value, parameters.2.2.1, parameters.2.2.2.1, right_parameter]
  change point true side (⟨1, time⟩ : Canonical) = _
  exact corner_terminal side time

/-- Read the same original physical image without altering its coordinate or parameter parents. -/
public abbrev physicalPoint (kind : Bool) (side : Fin 4) (parameters : Canonical) : Pair Rational 1 :=
  let image := Grid.image (physicalCoordinates kind side 0) (physicalCoordinates kind side 1) parameters
  ⟨image.x, image.y⟩

/-- Actual same-face outgoing incidence survives the entire constant phase action and both clearing squares. -/
public theorem leaving (side : Fin 4) (time : Rational) : 0 < leavingRatio side time ∧
    Path.value ((whole true side).edges 0) (1 : Rational) time =
      Pair.scale (leavingRatio side time)
        (Path.value ((whole false side).edges 2) (1 : Rational) (1 - time)) := by
  have retained := leaving_scaled side time
  rewrite [corner_bottom_image, side_top_image, ← side_coordinates] at retained
  change 0 < leavingRatio side time ∧ physicalPoint true side (⟨time, 0⟩ : Canonical) =
    Pair.scale (leavingRatio side time) (physicalPoint false side (⟨time, 1⟩ : Canonical)) at retained
  refine ⟨retained.1, ?_⟩
  rewrite [bottom_value, top_value, point_value, point_value]
  exact (congrArg (fun value : Pair Rational 1 => phaseFactors.get (Source.face side) * value) retained.2).trans
    (Pair.mul_scale _ _ _)

/-- Two actual constant face actions commute on the same entire complex coordinate image. -/
private theorem phase_interchange (first last value : Pair Rational 1) :
    first * (last * value) = last * (first * value) := by
  apply Pair.ext
  all_goals dsimp only [Pair.mul_re, Pair.mul_im]
  all_goals ring1

/-- Genuine incoming connector geometry retains both distinct face phases instead of identifying their discontinuity.

The two clearing squares come from the original physical corner and next
side. The phase factors are the original face-reference bank values;
no crossing, source-output or endpoint-phase equality is supplied.
-/
private theorem entering (side : Fin 4) (time : Rational) : 0 < 1 / enteringRatio side time ∧
    phaseFactors.get (Source.face side) *
      Path.value ((whole false (Sewing.following side)).edges 0) (1 : Rational) time =
      Pair.scale (1 / enteringRatio side time)
        (phaseFactors.get (Source.face (Sewing.following side)) *
          Path.value ((whole true side).edges 2) (1 : Rational) (1 - time)) := by
  have retained := entering_scaled side time
  rewrite [side_bottom_image, corner_top_image, ← side_coordinates] at retained
  change 0 < 1 / enteringRatio side time ∧ physicalPoint false (Sewing.following side) (⟨time, 0⟩ : Canonical) =
    Pair.scale (1 / enteringRatio side time) (physicalPoint true side (⟨time, 1⟩ : Canonical)) at retained
  refine ⟨retained.1, ?_⟩
  rewrite [bottom_value, top_value, point_value, point_value]
  have mapped := congrArg (fun value : Pair Rational 1 => phaseFactors.get (Source.face side) *
    (phaseFactors.get (Source.face (Sewing.following side)) * value)) retained.2
  apply mapped.trans
  rewrite [Pair.mul_scale, Pair.mul_scale]
  exact congrArg (Pair.scale (1 / enteringRatio side time)) (phase_interchange _ _ _)

end Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
