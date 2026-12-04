module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryPeriod

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundary
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryInventory
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryConnectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundarySewing

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSource

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Angular

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceZero

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base

import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
public import Purelib.Approximation.Gaussian.Equivalence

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

namespace Coframe.Triangle.Angular.Source.Boundary.FaceGreen

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling

/-- Each opaque generic head reader keeps the same original complete boundary observation. -/
private theorem head_original (occurrence : CoframeSources.Occurrence) :
    CoframeSources.head observations occurrence = Inventory.head occurrence :=
  (CoframeSources.head_observation observations occurrence).trans rfl

/-- Scalar reader equations transport the original finite word without unfolding any observation. -/
private theorem word_original (word : List CoframeSources.Occurrence) :
    Sum.sumList (word.map (CoframeSources.head observations)) = Sum.sumList (word.map Inventory.head) := by
  induction word with
  | nil => rfl
  | cons occurrence remaining prior => exact congrArg₂ CoherentNamed.add (head_original occurrence) prior

/-- The original complete inventory fold retains the generic reader's identical ordered source word. -/
public theorem inventory_original : Inventory.output =
    Sum.sumList (CoframeSources.inventory.map (CoframeSources.head observations)) :=
  (show Inventory.output = Sum.sumList (CoframeSources.inventory.map Inventory.head) from rfl).trans
    (word_original CoframeSources.inventory).symm

/-- The original outer fold retains both actual signed boundary blocks in their original order. -/
public theorem outer_original : Sewing.outerOutput =
    Sum.sumList (CoframeSources.outer.map (CoframeSources.head observations)) :=
  (show Sewing.outerOutput = Sum.sumList (CoframeSources.outer.map Inventory.head) from rfl).trans
    (word_original CoframeSources.outer).symm

/-- The terminal fold is the same six saved original heads, with no productive-head factory. -/
public theorem terminal_original : Period.output =
    Sum.sumList (CoframeSources.terminals.map (CoframeSources.head observations)) :=
  (show Period.output = Sum.sumList (CoframeSources.terminals.map Inventory.head) from rfl).trans
    (word_original CoframeSources.terminals).symm

/-- The left fold keeps its complete original reverse occurrence word and signed observations. -/
public theorem left_original : Period.leftOutput =
    Sum.sumList (CoframeSources.lefts.map (CoframeSources.head observations)) :=
  (show Period.leftOutput = Sum.sumList (CoframeSources.lefts.map Inventory.head) from rfl).trans
    (word_original CoframeSources.lefts).symm

/-- Construct only the missing complete area sum from the same original cached local Green heads. -/
@[expose] public def area := Sum.sumList (JacobianTriangle.word.map fun index => (comparisons.get index).area)

/-- Adopt the existing complete24-occurrence boundary fold beside the genuinely missing area aggregate. -/
@[expose] public def localGreen := CoframeSources.green_ofOutputs comparisons observations
  area Inventory.output rfl inventory_original

/-- Both complete aggregate cache fields retain their actual original operands. -/
public theorem localGreen_outputs : localGreen.area = area ∧ localGreen.sides = Inventory.output :=
  CoframeSources.green_ofOutputs_outputs comparisons observations area Inventory.output rfl inventory_original

/-- Adopt the original six paid area-zero controllers with their exact same local head provenance. -/
@[expose] public def zeros : CoframeSources.AreaZeros comparisons := .ofFn fun index =>
  Eq.mp (congrArg (fun value : CoherentNamed =>
    NamedEquivalent value.name (CoherentNamed.Coherence.exact 0).name) (comparison_area_original index).symm)
      (Source.zeroMeanings.get index)

/-- The only missing area aggregate payment consumes the same six retained original local factors. -/
@[expose] public def areaZero := CoframeSources.area_zero localGreen zeros none

/-- The original retained connector factors and actual ordered append/removal controllers supply the sewing cache. -/
@[expose] public def sewing : NamedEquivalent localGreen.sides.name Sewing.outerOutput.name :=
  Eq.mp (congrArg (fun value : CoherentNamed => NamedEquivalent value.name Sewing.outerOutput.name)
    localGreen_outputs.2.symm) (Sewing.reordered.trans Sewing.removed)

/-- The original two physical side velocities and original diagonal ray are the exact constant-side parents. -/
private def sideRays : VectorData (Point Rational) 3 :=
  .cons (sourceVelocities.get 0) (.cons (sourceVelocities.get 1)
    (.cons (Triangle.sourceRay 2) .nil))

/-- Each bounded even slot retains its actual original constant sparse ray tables. -/
private theorem side_ray_original (index : Fin 3) : Triangle.rays (CoframeSources.sideCode index) =
    (⟨Sparse.constant (sideRays.get index).x, Sparse.constant (sideRays.get index).y⟩ :
      Point (Sparse Rational 2)) := by
  refine Fin.cases rfl (fun middle => Fin.cases rfl (fun last => Fin.cases rfl
    (fun empty => Fin.elim0 empty) last) middle) index

/-- Original coefficient and constant-ray readbacks identify the same retained coordinate cache. -/
private theorem side_coordinates_original (index : Fin 3) : Triangle.coordinates (CoframeSources.sideCode index) =
    Grid.Matrix.coefficients (Triangle.matrices (CoframeSources.sideCode index))
      (⟨Sparse.constant (sideRays.get index).x, Sparse.constant (sideRays.get index).y⟩ :
        Point (Sparse Rational 2)) :=
  (Triangle.coordinates_original (CoframeSources.sideCode index)).trans
    (congrArg (Grid.Matrix.coefficients (Triangle.matrices (CoframeSources.sideCode index))) (side_ray_original index))

/-- Original left programmes admit their actual reversed whole polynomial image coefficients. -/
private theorem left_image (index : Fin 3) :
    ((programs.get (CoframeSources.sideCode index)).get 3).Admits (fun time =>
      -(⟨Path.turning ((Triangle.whole (CoframeSources.sideCode index)).edges 3)
        ((Triangle.whole (CoframeSources.sideCode index)).edges 3).derivatives 1 (1 - time), 0⟩ : Canonical)) := by
  apply (Boundary.left (CoframeSources.sideCode index)).congr
  intro time lower upper
  exact (Connectors.actual_coefficients (CoframeSources.sideCode index) time lower upper).2.2.2

/-- Original matrix, ray, jets and complete observation supply only the absent constant-left payment. -/
public def sideAt (index : Fin 3) : NamedEquivalent
    (CoframeSources.head observations (CoframeSources.sideCode index, 3)).name
    (CoherentNamed.Coherence.exact 0).name :=
  Eq.mp (congrArg (fun value : CoherentNamed =>
      NamedEquivalent value.name (CoherentNamed.Coherence.exact 0).name)
    (CoframeSources.head_observation observations (CoframeSources.sideCode index, 3)).symm)
      (CoframeSources.constant_left_zero
        (Triangle.matrices (CoframeSources.sideCode index)) (sideRays.get index)
        (Triangle.coordinates (CoframeSources.sideCode index)) (side_coordinates_original index)
        (Triangle.whole (CoframeSources.sideCode index)) 1 (by decide)
        ((programs.get (CoframeSources.sideCode index)).get 3) (left_image index)
        ((observations.get (CoframeSources.sideCode index)).get 3))

/-- Exact head provenance transports the entire original North stationary-left controller. -/
public def northZero : NamedEquivalent (CoframeSources.head observations (2, 3)).name
    (CoherentNamed.Coherence.exact 0).name :=
  Eq.mp (congrArg (fun value : CoherentNamed =>
      NamedEquivalent value.name (CoherentNamed.Coherence.exact 0).name)
    (CoframeSources.head_observation observations (2, 3)).symm) (North.Angular.Source.Zero.meanings.get 1)

/-- Keep the entire old North stationary-left factor; only two other left payments are absent. -/
@[expose] public def sideZeros : CoframeSources.SideZeros observations :=
  .cons (sideAt 0) (.cons northZero (.cons (sideAt 2) .nil))

/-- The complete old North left controller is retained without re-running its source or observer. -/
private theorem north_zero_original : sideZeros.get 1 = northZero := by rfl

/-- Construct only the missing three-corner whole fold with its original left programme heads in order5,3,1. -/
@[expose] public def cornerOutput := Sum.sumList (CoframeSources.corners.map (CoframeSources.head observations))

/-- General finite Green/source sewing pays the same old terminal word against its actual signed three-corner word. -/
@[expose] public def compared : NamedEquivalent Period.output.name (CoherentNamed.neg cornerOutput).name :=
  CoframeSources.compared localGreen observations zeros Connectors.faceMeanings sideZeros
    Sewing.outerOutput Period.output Period.leftOutput cornerOutput
    outer_original terminal_original left_original rfl
    (some areaZero) (some sewing) none (some Period.split)

/-- The actual general constructor keeps every saved Green, connector, stationary-left and split factor in its place. -/
private theorem compared_original : compared =
    CoframeSources.compared localGreen observations zeros Connectors.faceMeanings sideZeros
      Sewing.outerOutput Period.output Period.leftOutput cornerOutput
    outer_original terminal_original left_original rfl
      (some areaZero) (some sewing) none (some Period.split) := by rfl

end Coframe.Triangle.Angular.Source.Boundary.FaceGreen

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
