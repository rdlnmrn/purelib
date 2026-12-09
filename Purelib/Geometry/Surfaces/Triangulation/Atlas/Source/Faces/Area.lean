module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source.Area
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source.Word.Area
public import Purelib.Geometry.Surfaces.Atlas.Coverage
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Area
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Scale
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Flatten.Occurrence
import Purelib.Polynomial.Multivariate.Rational.Partial
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Mul

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Physical area meanings on mixed original face-source routes

Each selected original affine or independent-word face retains its exact
cell metrics, maps, families, programmes and source-bank pointer. The same
generic area view supplies its meaning without a replacement physical
owner. Coverage-selected residuals do not assert signed multiplicity.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Source

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner CornerEnumeration)
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Surfaces.Atlas (Chart CellPreimage CellCoverage)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.List
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Division.Prepared (Quotient)

open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {parameter : Rational}

namespace FaceInputs

/-- The retained original face curvature-expression chain. -/
@[expose] def curvature (input : FaceInputs parameter) :
    Metric.Curvature.Expressions input.connectionExpressions :=
  match input with
  | .inl retained => retained.physicalMetric.curvature
  | .inr retained => retained.physicalMetric.curvature

/-- The same original scaled face-connection cache. -/
@[expose] def scaled (input : FaceInputs parameter) :
    Scaled input.curvature input.factor :=
  match input with
  | .inl retained => retained.physicalMetric.scaled
  | .inr retained => retained.physicalMetric.scaled

/-- The original finite number of cells in this same face source bank. -/
@[expose] def cellCount (input : FaceInputs parameter) :
    Nat :=
  match input with
  | .inl retained => retained.filling.cellCount
  | .inr retained => retained.filling.cellCount

/-- The original per-cell native metric owners. -/
@[expose] def cellMetrics (input : FaceInputs parameter) :
    Fin input.cellCount → Metric.Field :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).metric.metric
  | .inr retained => fun cell => (retained.filling.cells cell).metric.metric

/-- The original per-cell native metric first banks. -/
@[expose] def cellPartials (input : FaceInputs parameter) :
    ∀ cell, Metric.Field.Expressions (input.cellMetrics cell) :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).metric.partials
  | .inr retained => fun cell => (retained.filling.cells cell).metric.partials

/-- The retained original per-cell connection-expression chains. -/
@[expose] def cellConnections (input : FaceInputs parameter) :
    ∀ cell, Metric.Connection.Expressions (input.cellMetrics cell) (input.cellPartials cell) :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).metric.connection
  | .inr retained => fun cell => (retained.filling.cells cell).metric.connection

/-- The retained original per-cell curvature-expression chains. -/
@[expose] def cellCurvatures (input : FaceInputs parameter) :
    ∀ cell, Metric.Curvature.Expressions (input.cellConnections cell) :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).metric.curvature
  | .inr retained => fun cell => (retained.filling.cells cell).metric.curvature

/-- The independent original quadratic parameter of every actual cell. -/
@[expose] def cellParameters (input : FaceInputs parameter) :
    Fin input.cellCount → Rational :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).metric.parameter
  | .inr retained => fun cell => (retained.filling.cells cell).metric.parameter

/-- The retained original per-cell determinant-density expressions. -/
@[expose] def cellDensities (input : FaceInputs parameter) :
    Fin input.cellCount → RationalFunction 2 :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).metric.density
  | .inr retained => fun cell => (retained.filling.cells cell).metric.density

/-- The original per-cell determinant factorizations. -/
theorem cellFactors (input : FaceInputs parameter) :
    ∀ cell, DeterminantFactor.Factorization
      (input.cellMetrics cell) (input.cellParameters cell) (input.cellDensities cell) :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).metric.factor
  | .inr retained => fun cell => (retained.filling.cells cell).metric.factor

/-- The same original scaled per-cell curvature caches. -/
@[expose] def cellScaled (input : FaceInputs parameter) :
    ∀ cell, Scaled (input.cellCurvatures cell) (input.cellFactors cell) :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).metric.scaled
  | .inr retained => fun cell => (retained.filling.cells cell).metric.scaled

/-- The original cell parameter boxes. -/
@[expose] def boxes (input : FaceInputs parameter) :
    Fin input.cellCount → Box :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).geometry.box
  | .inr retained => fun cell => (retained.filling.cells cell).geometry.box

/-- The original horizontal polynomial family columns. -/
@[expose] def horizontal (input : FaceInputs parameter) :
    Fin input.cellCount → Nat → Sparse Rational 2 :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).geometry.horizontal
  | .inr retained => fun cell => (retained.filling.cells cell).geometry.horizontal

/-- The original vertical polynomial family columns. -/
@[expose] def vertical (input : FaceInputs parameter) :
    Fin input.cellCount → Nat → Sparse Rational 2 :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).geometry.vertical
  | .inr retained => fun cell => (retained.filling.cells cell).geometry.vertical

/-- The original native region-map parents. -/
@[expose] def regions (input : FaceInputs parameter) :
    Fin input.cellCount → RationalMap :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).geometry.region
  | .inr retained => fun cell => (retained.filling.cells cell).geometry.region

/-- The original first and second banks of those same region maps. -/
@[expose] def regionPartials (input : FaceInputs parameter) :
    ∀ cell, RationalMap.Expressions (input.regions cell) :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).geometry.regionPartials
  | .inr retained => fun cell => (retained.filling.cells cell).geometry.regionPartials

/-- The exact original polynomial-boundary integral families. -/
@[expose] def families (input : FaceInputs parameter) :
    ∀ cell, Family (box := input.boxes cell) (input.horizontal cell) (input.vertical cell) :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).geometry.family
  | .inr retained => fun cell => (retained.filling.cells cell).geometry.family

/-- The original paid area residual scales. -/
@[expose] def areaScales (input : FaceInputs parameter) :
    Fin input.cellCount → Rational :=
  match input with
  | .inl retained => fun cell => (retained.filling.cells cell).geometry.areaScale
  | .inr retained => fun cell => (retained.filling.cells cell).geometry.areaScale

/-- The exact original cached area programmes. -/
@[expose] def areaPrograms (input : FaceInputs parameter) :
    VectorData CachedProgram input.cellCount :=
  match input with
  | .inl retained => retained.filling.sources.areaPrograms
  | .inr retained => retained.filling.sources.areaPrograms

/-- The original four-side source programme banks. -/
@[expose] def sidePrograms (input : FaceInputs parameter) :
    VectorData (VectorData RefinementProgram 4) input.cellCount :=
  match input with
  | .inl retained => retained.filling.sources.sidePrograms
  | .inr retained => retained.filling.sources.sidePrograms

/-- The same original typed mapped-curvature source bank. -/
@[expose] def curvatureSources (input : FaceInputs parameter) :
    Scaled.Sources input.cellScaled input.boxes input.horizontal input.vertical input.regions
      input.regionPartials input.families input.areaScales input.areaPrograms input.sidePrograms :=
  match input with
  | .inl retained => retained.filling.sources.curvatureSources
  | .inr retained => retained.filling.sources.curvatureSources

/-- The original ordered active cell word, including repeated occurrences. -/
@[expose] def cellWord (input : FaceInputs parameter) :
    List (Fin input.cellCount) :=
  match input with
  | .inl retained => retained.filling.mesh.cellWord
  | .inr retained => retained.filling.mesh.cellWord

/-- The complete original signed area/source whole comparison. -/
@[expose] def area (input : FaceInputs parameter) :
    Family.SourceComparison.SumComparison input.curvatureSources.bank input.cellWord :=
  match input with
  | .inl retained => retained.filling.mesh.area
  | .inr retained => retained.filling.mesh.area

/-- The original physical curvature head is the negative of its retained signed area whole.

Both construction routes retain this equation in their original physical
input. Reading it preserves the actual ordered cell word and its area/source
comparison, without deriving the sign from an Euler or period conclusion.
-/
theorem curvature_area (input : FaceInputs parameter) :
    input.curvatureHead = CoherentNamed.neg input.area.area := by
  cases input with
  | inl retained => exact retained.cornerExcess.positiveOriginal
  | inr retained => exact retained.cornerExcess.positiveOriginal

/-- The original own-period curvature quotient pays the negative signed physical area whole.

The product uses that quotient's actual prepared denominator. Its retained
cancellation controller and the original curvature-head equation identify
the same area whole; no new quotient, period preparation or area observation
is constructed.
-/
def curvature_area_quotient (input : FaceInputs parameter)
    (quotient : Quotient input.curvatureHead input.periodView.1) :
    NamedEquivalent (CoherentNamed.mul quotient.output quotient.prepared.denominator).name
      (CoherentNamed.neg input.area.area).name := by
  have original := input.curvature_area
  exact Eq.ndrec (motive := fun head : CoherentNamed =>
    NamedEquivalent (CoherentNamed.mul quotient.output quotient.prepared.denominator).name head.name)
    quotient.mul_denominator original

/-- The signed area whole retains the exact ordered original area-programme outputs.

The complete original source comparison supplies its area-word equation.
Each local bank entry then reads its same retained programme head, including
every repeated active cell occurrence.
-/
theorem area_word (input : FaceInputs parameter) :
    input.area.area = Additive.Sum.sumList
      (input.cellWord.map (fun cell => (input.areaPrograms.get cell).output)) :=
  (Family.SourceComparison.SumComparison.area_eq input.area).trans
    (Family.SourceComparison.Bank.area_word_eq input.curvatureSources.bank input.cellWord)

/-- The physical curvature head is the negative of its exact original area-programme word. -/
theorem curvature_word (input : FaceInputs parameter) :
    input.curvatureHead = CoherentNamed.neg (Additive.Sum.sumList
      (input.cellWord.map (fun cell => (input.areaPrograms.get cell).output))) :=
  input.curvature_area.trans (congrArg CoherentNamed.neg input.area_word)

/-- The same retained normalized curvature output is division of its actual signed physical programme word.

The original quotient output, prepared denominator and apartness are
retained. This is a literal whole-name readback, so subsequent recordings
refine the same original physical processes without another quotient,
programme, observation or denominator preparation.
-/
theorem curvature_quotient_word (input : FaceInputs parameter)
    (quotient : Quotient input.curvatureHead input.periodView.1) :
    quotient.output = Division.Prepared.quotient quotient.prepared (CoherentNamed.neg (Additive.Sum.sumList
      (input.cellWord.map (fun cell => (input.areaPrograms.get cell).output)))) :=
  quotient.output_eq.trans (congrArg (Division.Prepared.quotient quotient.prepared) input.curvature_word)

/-- The same generic source-bank view interprets either original face in its native metric. -/
abbrev SameChartArea (input : FaceInputs parameter) :=
  Scaled.Sources.SameChartArea input.curvatureSources input.scaled

/-- The same generic chart-area record retains either original face source bank. -/
abbrev ChartArea (input : FaceInputs parameter) := Scaled.Sources.ChartArea input.curvatureSources

/-- Compare the original curvature with a retained oppositely oriented area aggregate.

The reversed aggregate is compared with the negative of the original first
aggregate. Both aggregates and the two own-period quotients remain unchanged.
Geometry and provenance for the reversed comparison are supplied by its
constructing sewing operation.
-/
def curvature_reference_reversed (input : FaceInputs parameter)
    {lastCount : Nat} {lastAreas : VectorData CachedProgram lastCount}
    {firstPrograms : VectorData (VectorData RefinementProgram 4) input.cellCount}
    {lastPrograms : VectorData (VectorData RefinementProgram 4) lastCount}
    {firstLocals : Family.SourceComparison.Bank input.areaPrograms firstPrograms}
    {lastLocals : Family.SourceComparison.Bank lastAreas lastPrograms}
    {lastIndices : List (Fin lastCount)}
    (first : Family.SourceComparison.SumComparison firstLocals input.cellWord)
    (last : Family.SourceComparison.SumComparison lastLocals lastIndices)
    (sewn :
      (retainedFirst : {value : Family.SourceComparison.SumComparison firstLocals input.cellWord // value = first}) ×
      (retainedLast : {value : Family.SourceComparison.SumComparison lastLocals lastIndices // value = last}) ×
        NamedEquivalent retainedLast.val.area.name (CoherentNamed.neg retainedFirst.val.area).name)
    (nativeQuotient : Quotient input.curvatureHead input.periodView.1)
    (referenceQuotient : Quotient last.area input.periodView.1) :
    {retainedFace : FaceInputs parameter // retainedFace = input} ×
      {value : Family.SourceComparison.SumComparison firstLocals input.cellWord // value = first} ×
      {value : Family.SourceComparison.SumComparison lastLocals lastIndices // value = last} ×
      NamedEquivalent input.curvatureHead.name last.area.name ×
      NamedEquivalent nativeQuotient.output.name referenceQuotient.output.name := by
  have areaOriginal : first.area = input.area.area :=
    (Family.SourceComparison.SumComparison.area_eq first).trans
      ((Family.SourceComparison.Bank.area_word_eq firstLocals input.cellWord).trans input.area_word.symm)
  have firstOriginal : sewn.1.val.area = input.area.area :=
    (congrArg (fun value : Family.SourceComparison.SumComparison firstLocals input.cellWord => value.area)
      sewn.1.property).trans areaOriginal
  have lastOriginal : sewn.2.1.val.area = last.area :=
    congrArg (fun value : Family.SourceComparison.SumComparison lastLocals lastIndices => value.area)
      sewn.2.1.property
  have areas : NamedEquivalent last.area.name (CoherentNamed.neg input.area.area).name :=
    Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent last.area.name (CoherentNamed.neg head).name)
      (Eq.ndrec (motive := fun head : CoherentNamed =>
        NamedEquivalent head.name (CoherentNamed.neg sewn.1.val.area).name) sewn.2.2 lastOriginal) firstOriginal
  have curvature : NamedEquivalent input.curvatureHead.name last.area.name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name last.area.name)
      areas.symm input.curvature_area.symm
  exact ⟨⟨input, rfl⟩, sewn.1, sewn.2.1, curvature,
    nativeQuotient.respects referenceQuotient (NamedEquivalent.refl _) curvature⟩

end FaceInputs

namespace Faces

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {parameters : Fin faceCount → Rational}

/-- The normalized physical curvature whole retains every original signed area programme in its own face units.

Each supplied quotient keeps the actual preparation of that same face's
period. The original outer face order and every local cell occurrence are
retained literally; no common denominator, new source or aggregate comparison
is supplied or constructed by this readback.
-/
theorem curvature_words (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (quotients : ∀ face, Quotient (faces face).curvatureHead (faces face).periodView.1)
    (word : List (Fin faceCount)) (whole : CoherentNamed)
    (original : whole = Additive.Sum.sumList (word.map (fun face => (quotients face).output))) :
    whole = Additive.Sum.sumList (word.map (fun face =>
      Division.Prepared.quotient (quotients face).prepared (CoherentNamed.neg (Additive.Sum.sumList
        ((faces face).cellWord.map (fun cell => ((faces face).areaPrograms.get cell).output)))))) :=
  original.trans (congrArg Additive.Sum.sumList (Data.List.Map.map_congr_left
    (fun face _member => (faces face).curvature_quotient_word (quotients face))))

/-- A genuine original physical area-source bank retains the same complete old Green bank pointer. -/
abbrev AreaSource (input : FaceInputs parameter) (view : input.SameChartArea) :=
  {retained : Scaled.Sources view.scaledAt input.boxes input.horizontal input.vertical input.regions
    input.regionPartials input.families input.areaScales input.areaPrograms input.sidePrograms //
      retained.bank = input.curvatureSources.bank}

/-- Each original face retains its own metric-identity source view and unchanged programme bank. -/
abbrev AreaSources (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).SameChartArea) :=
  DependentVector (fun face => AreaSource (faces face) (views face))

/-- Adopt a complete bank or its supplied original rows before constructing only missing metric-identity views. -/
def prepareAreaSources (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).SameChartArea) (cached : Option (AreaSources faces views))
    (rows : ∀ face, Option (AreaSource (faces face) (views face))) : AreaSources faces views :=
  match cached with
  | some retained => retained
  | none => .ofFn fun face =>
      match rows face with
      | some retained => retained
      | none => ⟨(views face).sources, (views face).sources_bank⟩

/-- A supplied whole physical source bank is adopted literally. -/
theorem prepareAreaSources_saved (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).SameChartArea) (retained : AreaSources faces views)
    (rows : ∀ face, Option (AreaSource (faces face) (views face))) :
    prepareAreaSources faces views (some retained) rows = retained := by rfl

/-- Missing whole-bank construction retains any supplied original face row literally. -/
theorem prepareAreaSources_row (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).SameChartArea) (rows : ∀ face, Option (AreaSource (faces face) (views face)))
    (face : Fin faceCount) (retained : AreaSource (faces face) (views face)) (saved : rows face = some retained) :
    (prepareAreaSources faces views none rows).get face = retained := by
  change (DependentVector.ofFn (fun face => match rows face with
    | some retained => retained
    | none => ⟨(views face).sources, (views face).sources_bank⟩)).get face = retained
  rewrite [DependentVector.ofFn_get, saved]
  rfl

/-- Every retained physical source row keeps the complete original area and connection comparison bank. -/
theorem area_bank (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).SameChartArea) (areas : AreaSources faces views) (face : Fin faceCount) :
    (areas.get face).val.bank = (faces face).curvatureSources.bank := (areas.get face).property

/-- The same original signed area programme integrates the actual native face curvature on its original region.

The supplied original source row is consumed directly. Both metric chains,
the same face's native parameter, region Jacobian, family, programme and
residual scale retain their original owners. Other faces keep independent
parameters; no bank is prepared in this reader.
-/
theorem area_integrates (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).SameChartArea) (areas : AreaSources faces views)
    (face : Fin faceCount) (cell : Fin (faces face).cellCount) :
    Family.Integrates ((faces face).families cell)
      (fun point => -(faces face).scaled.curvatureCoefficient.eval
        (Point.environment (((faces face).regions cell).eval ⟨point.re, point.im⟩)) *
          ((faces face).regionPartials cell).determinant.eval
            (fun component => if component.val = 0 then point.re else point.im))
      ((faces face).areaScales cell) ((faces face).areaPrograms.get cell) :=
  (views face).integrates_ofSources (areas.get face).val cell

/-- The actual cell label retains its original face and that face's own bounded cell index. -/
abbrev AreaCell (faces : (face : Fin faceCount) → FaceInputs (parameters face)) :=
  (face : Fin faceCount) × Fin (faces face).cellCount

/-- Read the same original parameter box of an actual retained face-cell label. -/
@[expose] def areaBox (faces : (face : Fin faceCount) → FaceInputs (parameters face)) (cell : AreaCell faces) : Box :=
  (faces cell.1).boxes cell.2

/-- Read the same original region map at an actual retained face-cell label. -/
@[expose] def areaMap (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (cell : AreaCell faces) : RationalMap := (faces cell.1).regions cell.2

/-- The face-major area word keeps every original active cell list in its unchanged occurrence order. -/
@[expose] def areaWord (faces : (face : Fin faceCount) → FaceInputs (parameters face)) : List (AreaCell faces) :=
  (List.ofFn fun face : Fin faceCount => face).flatMap
    (fun face => (faces face).cellWord.map fun cell => ⟨face, cell⟩)

/-- A genuine physical preimage reads the original programme residual at its actual chart coordinate.

The chart's true inverse and native region-domain witness identify the
physical point. The original selected cell, parameter, model depth and
signed Jacobian remain unchanged. This reads one covered occurrence;
it does not sum overlapping cells or assert integral multiplicity.
-/
theorem preimage_residual {Ambient : Type*}
    (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).SameChartArea) (areas : AreaSources faces views)
    {position : Fin faceCount → Point Rational → Ambient} {coordinates : Fin faceCount → Ambient → Point Rational}
    {domains : Fin faceCount → Point Rational → Prop} {regions : Fin faceCount → Ambient → Prop}
    (charts : ∀ face, Chart (position face) (coordinates face) (domains face) (regions face))
    (nativeInside : ∀ cell : AreaCell faces, cell ∈ areaWord faces → ∀ point : Point Rational,
      (areaBox faces cell).Contains ⟨point.x, point.y⟩ → (domains cell.1) ((areaMap faces cell).eval point))
    {face : Fin faceCount} {ambient : Ambient}
    (saved : CellPreimage position (fun cell : AreaCell faces => cell.1) (areaBox faces) (areaMap faces)
      (areaWord faces) face ambient) (depth : Nat) :
    let cell := saved.1
    let point := saved.2.val
    (-(faces cell.1).scaled.curvatureCoefficient.eval (Point.environment (coordinates cell.1 ambient)) *
        ((faces cell.1).regionPartials cell.2).determinant.eval (Point.environment point) -
      (Sparse.sub (Sparse.derivative 0 ((faces cell.1).vertical cell.2 depth))
        (Sparse.derivative 1 ((faces cell.1).horizontal cell.2 depth))).eval (Point.environment point)) ^ 2 ≤
      quarterRadius ((faces cell.1).areaScales cell.2) depth := by
  let cell := saved.1
  let point := saved.2.val
  have inside := nativeInside cell saved.2.property.1 point saved.2.property.2.2.1
  have image : position cell.1 ((areaMap faces cell).eval point) = ambient :=
    (congrArg (fun index => position index ((areaMap faces cell).eval point)) saved.2.property.2.1).trans
      saved.2.property.2.2.2.2
  have actual : (areaMap faces cell).eval point = coordinates cell.1 ambient :=
    ((charts cell.1).coordinates_position _ inside).symm.trans (congrArg (coordinates cell.1) image)
  have paid := (area_integrates faces views areas cell.1 cell.2).residual depth
    (⟨point.x, point.y⟩ : Canonical) saved.2.property.2.2.1
  change (-(faces cell.1).scaled.curvatureCoefficient.eval
    (Point.environment ((areaMap faces cell).eval point)) *
      ((faces cell.1).regionPartials cell.2).determinant.eval (Point.environment point) -
    (Sparse.sub (Sparse.derivative 0 ((faces cell.1).vertical cell.2 depth))
      (Sparse.derivative 1 ((faces cell.1).horizontal cell.2 depth))).eval (Point.environment point)) ^ 2 ≤ _ at paid
  rewrite [actual] at paid
  exact paid

/-- A chart-interpreted source row retains the complete original programme bank and its native owners. -/
abbrev ChartSource (input : FaceInputs parameter) (view : input.ChartArea) :=
  {retained : view.Source // retained.bank = input.curvatureSources.bank}

/-- Every original face retains the source banks for its actual per-cell chart and parameter data. -/
abbrev ChartSources (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) :=
  DependentVector (fun face => ChartSource (faces face) (views face))

/-- Adopt whole or row caches before forming missing chart-metric identity views of the original source banks. -/
def prepareChartSources (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (cached : Option (ChartSources faces views))
    (rows : ∀ face, Option (ChartSource (faces face) (views face))) : ChartSources faces views :=
  match cached with
  | some retained => retained
  | none => .ofFn fun face =>
      match rows face with
      | some retained => retained
      | none => ⟨(views face).sources, (views face).sources_bank⟩

/-- A supplied complete chart-source cache is returned literally. -/
theorem prepareChartSources_saved (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (retained : ChartSources faces views)
    (rows : ∀ face, Option (ChartSource (faces face) (views face))) :
    prepareChartSources faces views (some retained) rows = retained := by rfl

/-- A missing whole cache adopts each supplied original chart-source row without reconstruction. -/
theorem prepareChartSources_row (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (rows : ∀ face, Option (ChartSource (faces face) (views face)))
    (face : Fin faceCount) (retained : ChartSource (faces face) (views face)) (saved : rows face = some retained) :
    (prepareChartSources faces views none rows).get face = retained := by
  change (DependentVector.ofFn (fun face => match rows face with
    | some retained => retained
    | none => ⟨(views face).sources, (views face).sources_bank⟩)).get face = retained
  rewrite [DependentVector.ofFn_get, saved]
  rfl

/-- The physical chart interpretation preserves the same original complete Green source-bank pointer. -/
theorem chart_bank (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views) (face : Fin faceCount) :
    (areas.get face).val.bank = (faces face).curvatureSources.bank := (areas.get face).property

/-- Genuine retained chart jets give each unchanged signed programme its actual physical area meaning.

The physical curvature/density owner and orientation are those of that
original cell chart. Its original parameter need not equal the face word's
parameter. Neither programme samples nor residual scales change, and
nothing requires an inverse for the possibly collapsed region map.
-/
theorem chart_integrates (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (face : Fin faceCount) (cell : Fin (faces face).cellCount) :
    Family.Integrates ((faces face).families cell)
      (fun point => -((views face).cells cell).orientation.sign *
        ((views face).cells cell).physical.scaled.curvatureCoefficient.eval
          (Point.environment (((views face).cells cell).composite.map.eval ⟨point.re, point.im⟩)) *
        ((views face).cells cell).composite.expressions.determinant.eval
          (fun component => if component.val = 0 then point.re else point.im))
      ((faces face).areaScales cell) ((faces face).areaPrograms.get cell) :=
  (views face).integrates_ofSources (areas.get face).val cell

/-- A chart-cell tagged observation compares with the same original area output ball.

Its source readings use the original signed physical curvature and composite
determinant. The selected box mesh, preparation and output ball retain their
actual indices and separately paid finite errors. -/
theorem chart_tagged_output_center_error_sq_le
    (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (face : Fin faceCount) (cell : Fin (faces face).cellCount)
    (radius target : Rational) (positive : 0 < radius) (targetPositive : 0 < target)
    (state : ((faces face).areaPrograms.get cell).output.name.process.State) :
    let program := (faces face).areaPrograms.get cell
    let depth := Family.Integrates.requestDepth ((faces face).areaScales cell) radius
    let model := Sparse.sub (Sparse.derivative 0 ((faces face).vertical cell depth))
      (Sparse.derivative 1 ((faces face).horizontal cell depth))
    let source := fun point : Canonical => -((views face).cells cell).orientation.sign *
      ((views face).cells cell).physical.scaled.curvatureCoefficient.eval
        (Point.environment (((views face).cells cell).composite.map.eval ⟨point.re, point.im⟩)) *
      ((views face).cells cell).composite.expressions.determinant.eval
        (fun component => if component.val = 0 then point.re else point.im)
    let observation := (Family.Integrates.requestMesh ((faces face).boxes cell) model radius).observe source
    let prepared := program.prepare ⟨depth, target, targetPositive⟩
    let ball := program.output.name.process.ball state
    Norm.Basic.normSq (ball.center - (⟨observation.total, 0⟩ : Canonical)) ≤
      2 * (4 * (prepared.radiusSq + ball.radiusSq) +
        (radius * Box.Content.boxContent ((faces face).boxes cell)) ^ 2) :=
  (chart_integrates faces views areas face cell).request_output_center_error_sq_le
    radius target positive targetPositive state

/-- One positive squared-error request controls the original chart observation and refined area output.

The selected mesh reads the signed physical curvature and composite
determinant on the original chart cell. The original output process refines
its supplied state independently of the source-model stage. -/
theorem chart_tagged_output_request
    (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (face : Fin faceCount) (cell : Fin (faces face).cellCount)
    (target : Rational) (positive : 0 < target)
    (state : ((faces face).areaPrograms.get cell).output.name.process.State) :
    let program := (faces face).areaPrograms.get cell
    let radius := Family.Integrates.outputRequestRadius ((faces face).boxes cell) target
    let outputTarget := Family.Integrates.outputRequestTarget target
    let depth := Family.Integrates.requestDepth ((faces face).areaScales cell) radius
    let model := Sparse.sub (Sparse.derivative 0 ((faces face).vertical cell depth))
      (Sparse.derivative 1 ((faces face).horizontal cell depth))
    let source := fun point : Canonical => -((views face).cells cell).orientation.sign *
      ((views face).cells cell).physical.scaled.curvatureCoefficient.eval
        (Point.environment (((views face).cells cell).composite.map.eval ⟨point.re, point.im⟩)) *
      ((views face).cells cell).composite.expressions.determinant.eval
        (fun component => if component.val = 0 then point.re else point.im)
    let observation := (Family.Integrates.requestMesh ((faces face).boxes cell) model radius).observe source
    let refined := program.output.name.process.refine state outputTarget
      (Family.Integrates.outputRequestTarget_positive positive)
    let ball := program.output.name.process.ball refined
    ball.radiusSq < outputTarget ∧
      Norm.Basic.normSq (ball.center - (⟨observation.total, 0⟩ : Canonical)) < target :=
  (chart_integrates faces views areas face cell).output_request target positive state

/-- The signed physical source of an original chart-cell occurrence. -/
@[expose] def chartTaggedSource (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (cell : AreaCell faces) : Canonical → Rational :=
  fun point => -((views cell.1).cells cell.2).orientation.sign *
    ((views cell.1).cells cell.2).physical.scaled.curvatureCoefficient.eval
      (Point.environment (((views cell.1).cells cell.2).composite.map.eval ⟨point.re, point.im⟩)) *
    ((views cell.1).cells cell.2).composite.expressions.determinant.eval
      (fun component => if component.val = 0 then point.re else point.im)

/-- Select the actual original chart-cell mesh for a positive output request. -/
@[expose] def chartTaggedMesh (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (cell : AreaCell faces) (target : Rational) :=
  let radius := Family.Integrates.outputRequestRadius ((faces cell.1).boxes cell.2) target
  let depth := Family.Integrates.requestDepth ((faces cell.1).areaScales cell.2) radius
  let model := Sparse.sub (Sparse.derivative 0 ((faces cell.1).vertical cell.2 depth))
    (Sparse.derivative 1 ((faces cell.1).horizontal cell.2 depth))
  Family.Integrates.requestMesh ((faces cell.1).boxes cell.2) model radius

/-- Materialize the original signed chart observation for the selected request. -/
@[expose] def chartTaggedObservation (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (cell : AreaCell faces) (target : Rational) :=
  (chartTaggedMesh faces cell target).observe (chartTaggedSource faces views cell)

/-- Read an original ordered area occurrence by position, retaining repeated cell labels. -/
@[expose] def areaOccurrence (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (index : Fin (areaWord faces).length) : AreaCell faces :=
  (areaWord faces)[index.val]'index.isLt

/-- The retained data type for one requested original chart occurrence. -/
@[expose] def ChartOccurrence (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (cell : AreaCell faces) (target : Rational) :=
  ((faces cell.1).areaPrograms.get cell.2).output.name.process.State ×
    Enclosure.Ball ×
    Box.PolynomialBoundary.Tagged.Mesh.Observation (chartTaggedMesh faces cell target)
      (chartTaggedSource faces views cell)

/-- Refine and observe one original occurrence, retaining its actual state, ball and signed mesh readings. -/
@[expose] def chartOccurrence (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (cell : AreaCell faces)
    (target : Rational) (positive : 0 < target)
    (state : ((faces cell.1).areaPrograms.get cell.2).output.name.process.State) :
    ChartOccurrence faces views cell target :=
  let process := ((faces cell.1).areaPrograms.get cell.2).output.name.process
  let refined := process.refine state (Family.Integrates.outputRequestTarget target)
    (Family.Integrates.outputRequestTarget_positive positive)
  (refined, process.ball refined, chartTaggedObservation faces views cell target)

/-- The cached original observation and refined output satisfy their local paid request. -/
theorem chartOccurrence_paid (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (cell : AreaCell faces) (target : Rational) (positive : 0 < target)
    (state : ((faces cell.1).areaPrograms.get cell.2).output.name.process.State) :
    let row := chartOccurrence faces views cell target positive state
    row.2.1.radiusSq < Family.Integrates.outputRequestTarget target ∧
      Norm.Basic.normSq (row.2.1.center - (⟨row.2.2.total, 0⟩ : Canonical)) < target := by
  exact chart_tagged_output_request faces views areas cell.1 cell.2 target positive state

/-- Materialize each original ordered occurrence independently at the common allocated request.

The input states are indexed by positions in the original word, not by cell
labels. Repeated labels can therefore carry different states and retain
separate refinements and observations. An empty word produces an empty spine.
-/
@[expose] def chartOccurrences (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State)) :=
  let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
  let budgetPositive := Additive.Sum.occurrenceTarget_positive target positive (areaWord faces)
  DependentVector.ofFn fun index => chartOccurrence faces views (areaOccurrence faces index)
    budget budgetPositive (states.get index)

/-- Every stored row comes from its own original position-indexed state and chart observation. -/
theorem chartOccurrences_original (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State))
    (index : Fin (areaWord faces).length) :
    let cell := areaOccurrence faces index
    let process := ((faces cell.1).areaPrograms.get cell.2).output.name.process
    let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
    let row := (chartOccurrences faces views target positive states).get index
    row.1 = process.refine (states.get index) (Family.Integrates.outputRequestTarget budget)
        (Family.Integrates.outputRequestTarget_positive
          (Additive.Sum.occurrenceTarget_positive target positive (areaWord faces))) ∧
      row.2.1 = process.ball row.1 ∧
      row.2.2 = chartTaggedObservation faces views cell budget := by
  unfold chartOccurrences
  rewrite [DependentVector.ofFn_get]
  exact ⟨rfl, rfl, rfl⟩

/-- Every materialized occurrence retains its own paid output and signed chart observation. -/
theorem chartOccurrences_paid (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State))
    (index : Fin (areaWord faces).length) :
    let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
    let row := (chartOccurrences faces views target positive states).get index
    row.2.1.radiusSq < Family.Integrates.outputRequestTarget budget ∧
      Norm.Basic.normSq (row.2.1.center - (⟨row.2.2.total, 0⟩ : Canonical)) < budget := by
  change (let row := (DependentVector.ofFn fun index => chartOccurrence faces views
    (areaOccurrence faces index) (Additive.Sum.occurrenceTarget target (areaWord faces))
    (Additive.Sum.occurrenceTarget_positive target positive (areaWord faces)) (states.get index)).get index
    row.2.1.radiusSq < _ ∧ Norm.Basic.normSq (row.2.1.center -
      (⟨row.2.2.total, 0⟩ : Canonical)) < _)
  rewrite [DependentVector.ofFn_get]
  exact chartOccurrence_paid faces views areas (areaOccurrence faces index) _ _ (states.get index)

/-- The ordered positions of the complete original area word. -/
@[expose] def areaPositions (faces : (face : Fin faceCount) → FaceInputs (parameters face)) :
    List (Fin (areaWord faces).length) := List.ofFn fun index => index

/-- Reading the ordered positions recovers the complete original word, including repeats and the empty word. -/
theorem areaPositions_original (faces : (face : Fin faceCount) → FaceInputs (parameters face)) :
    (areaPositions faces).map (areaOccurrence faces) = areaWord faces := by
  exact OfFn.Basic.map_ofFn.trans
    (OfFn.Basic.ofFn_getElem (areaWord faces))

/-- Sum the retained occurrence balls and the same signed tagged observations in original order. -/
@[expose] def chartOccurrenceTotals (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (budget : Rational)
    (rows : DependentVector (fun index : Fin (areaWord faces).length =>
      ChartOccurrence faces views (areaOccurrence faces index) budget)) : Canonical × Canonical :=
  let positions := areaPositions faces
  (Norm.Sum.Basic.gaussianSum (positions.map fun index => (rows.get index).2.1.center),
    Norm.Sum.Basic.gaussianSum (positions.map fun index =>
      (⟨(rows.get index).2.2.total, 0⟩ : Canonical)))

/-- The original occurrence readings pay their ordered finite-total discrepancy.

The same stored rows supply both totals and the local bounds. The factor is
the square of the original occurrence count, including the zero-count case.
-/
theorem chartOccurrences_total_le (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State)) :
    let rows := chartOccurrences faces views target positive states
    let totals := chartOccurrenceTotals faces views (Additive.Sum.occurrenceTarget target (areaWord faces)) rows
    Norm.Basic.normSq (totals.1 - totals.2) ≤
      ((areaWord faces).length : Rational) *
        (((areaWord faces).length : Rational) * Additive.Sum.occurrenceTarget target (areaWord faces)) := by
  let rows := chartOccurrences faces views target positive states
  have paid := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le (areaPositions faces)
    (fun index => (rows.get index).2.1.center)
    (fun index => (⟨(rows.get index).2.2.total, 0⟩ : Canonical))
    (fun index _ => (chartOccurrences_paid faces views areas target positive states index).2.le)
  change Norm.Basic.normSq ((chartOccurrenceTotals faces views _ rows).1 -
    (chartOccurrenceTotals faces views _ rows).2) ≤ _
  change Norm.Basic.normSq
    (Norm.Sum.Basic.gaussianSum ((areaPositions faces).map fun index => (rows.get index).2.1.center) -
      Norm.Sum.Basic.gaussianSum ((areaPositions faces).map fun index =>
        (⟨(rows.get index).2.2.total, 0⟩ : Canonical))) ≤ _
  have length : (areaPositions faces).length = (areaWord faces).length := OfFn.Basic.length_ofFn
  rewrite [length] at paid
  exact paid

/-- Construct the original occurrence cache once and retain both totals computed from it. -/
@[expose] def chartTotal (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State)) :=
  let rows := chartOccurrences faces views target positive states
  (rows, chartOccurrenceTotals faces views (Additive.Sum.occurrenceTarget target (areaWord faces)) rows)

/-- The retained total uses the count-squared payment of its actual original rows. -/
theorem chartTotal_le (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State)) :
    let result := chartTotal faces views target positive states
    Norm.Basic.normSq (result.2.1 - result.2.2) ≤
      ((areaWord faces).length : Rational) *
        (((areaWord faces).length : Rational) * Additive.Sum.occurrenceTarget target (areaWord faces)) :=
  chartOccurrences_total_le faces views areas target positive states

/-- The independently retained original occurrence readings pay the positive total request.

The two totals use the same position-indexed rows. This bound includes an
empty word and repeated cell labels; it does not identify this sum of
independently refined centers with a reading of the saved whole process.
-/
theorem chartTotal_lt (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State)) :
    let result := chartTotal faces views target positive states
    Norm.Basic.normSq (result.2.1 - result.2.2) < target := by
  have portion : target / 16 < target := by
    apply (Purelib.Data.Rat.Fraction.Order.Field.div_lt_iff_pos (by decide : (0 : Rational) < 16)).2
    calc
      target = target * 1 := (Purelib.Data.Rat.Fraction.Field.mul_one_direct target).symm
      _ < target * 16 := Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct
        positive (by decide)
  exact ((chartTotal_le faces views areas target positive states).trans
    (Additive.Sum.occurrenceTarget_paid target positive (areaWord faces))).trans_lt portion

/-- For one face, the atlas word is that face's original word with its face index attached. -/
theorem areaWord_single {parameter : Rational} (faces : Fin 1 → FaceInputs parameter) :
    areaWord faces = (faces 0).cellWord.map (fun cell => ⟨0, cell⟩) := by
  unfold areaWord
  rewrite [OfFn.Basic.ofFn_succ, List.ofFn_zero]
  change (faces 0).cellWord.map (fun cell => (⟨0, cell⟩ : AreaCell faces)) ++ [] = _
  exact Purelib.Data.List.Append.append_nil _

/-- The original cell at a position in one retained face's ordered active word. -/
@[expose] def faceAreaOccurrence (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (face : Fin faceCount) (index : Fin (faces face).cellWord.length) : AreaCell faces :=
  ⟨face, (faces face).cellWord[index.val]'index.isLt⟩

/-- The original face-major area word as the same ordered table of face blocks. -/
@[expose] def areaBlocks (faces : (face : Fin faceCount) → FaceInputs (parameters face)) :
    List (List (AreaCell faces)) :=
  List.ofFn fun face => (faces face).cellWord.map fun cell => ⟨face, cell⟩

/-- Flattening the original face blocks recovers the original area occurrence word. -/
theorem areaWord_blocks (faces : (face : Fin faceCount) → FaceInputs (parameters face)) :
    areaWord faces = (areaBlocks faces).flatten := by
  unfold areaWord areaBlocks
  exact (Flatten.flatMap_eq _ _).trans (congrArg List.flatten OfFn.Basic.map_ofFn)

/-- Embed one face-local occurrence at its original face-major prefix offset.

The position is computed from the actual ordered block lengths. It reads the
same original face and cell, even for repeated cell labels and empty blocks.
-/
def faceAreaPosition (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (face : Fin faceCount) (index : Fin (faces face).cellWord.length) :
    {position : Fin (areaWord faces).length //
      areaOccurrence faces position = faceAreaOccurrence faces face index ∧
        position.val = ((areaBlocks faces).take face.val).flatten.length + index.val} := by
  let blocks := areaBlocks faces
  have blocksLength : blocks.length = faceCount := OfFn.Basic.length_ofFn
  let outer : Fin blocks.length := ⟨face.val, blocksLength.symm ▸ face.isLt⟩
  have selected : blocks[outer.val]'outer.isLt =
      (faces face).cellWord.map (fun cell => (⟨face, cell⟩ : AreaCell faces)) :=
    OfFn.Basic.getElem_ofFn
      (fun face => (faces face).cellWord.map fun cell => (⟨face, cell⟩ : AreaCell faces)) face outer.isLt
  have innerBound : index.val < (blocks[outer.val]'outer.isLt).length := by
    rewrite [selected, Purelib.Data.List.Map.length_map]
    exact index.isLt
  let inner : Fin (blocks[outer.val]'outer.isLt).length := ⟨index.val, innerBound⟩
  let found := Flatten.position blocks outer inner
  have wordLength : (areaWord faces).length = blocks.flatten.length := congrArg List.length (areaWord_blocks faces)
  let position : Fin (areaWord faces).length := ⟨found.val.val, wordLength.symm ▸ found.val.isLt⟩
  have selectedBound : index.val <
      ((faces face).cellWord.map (fun cell => (⟨face, cell⟩ : AreaCell faces))).length := by
    rewrite [Purelib.Data.List.Map.length_map]
    exact index.isLt
  have read := (getElem_congr selected (show inner.val = index.val from rfl) inner.isLt).trans
    (Purelib.Data.List.Map.getElem_map (fun cell => (⟨face, cell⟩ : AreaCell faces))
      (faces face).cellWord index.val index.isLt selectedBound)
  have original := getElem_congr (areaWord_blocks faces) (show position.val = found.val.val from rfl) position.isLt
  exact ⟨position, original.trans (found.property.1.trans read), found.property.2⟩

/-- Read the original ordered cached centres and signed tagged chart totals for one face. -/
@[expose] def faceChartTotals (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount) (budget : Rational)
    (rows : DependentVector (fun index : Fin (faces face).cellWord.length =>
      ChartOccurrence faces views (faceAreaOccurrence faces face index) budget)) : Canonical × Canonical :=
  (Norm.Sum.Basic.gaussianSum (List.ofFn fun index => (rows.get index).2.1.center),
    Norm.Sum.Basic.gaussianSum (List.ofFn fun index => (⟨(rows.get index).2.2.total, 0⟩ : Canonical)))

/-- Transporting a cached chart row preserves its original state-ball equation. -/
private theorem chartOccurrence_transport_ball
    (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (budget : Rational) {first last : AreaCell faces}
    (same : first = last) (row : ChartOccurrence faces views first budget)
    (saved : row.2.1 = ((faces first.1).areaPrograms.get first.2).output.name.process.ball row.1) :
    let moved : ChartOccurrence faces views last budget := same ▸ row
    moved.2.1 = ((faces last.1).areaPrograms.get last.2).output.name.process.ball moved.1 := by
  cases same
  exact saved

/-- Transporting a chart occurrence preserves both cached numerical readings. -/
private theorem chartOccurrence_transport_totals
    (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (budget : Rational) {first last : AreaCell faces}
    (same : first = last) (row : ChartOccurrence faces views first budget) :
    let moved : ChartOccurrence faces views last budget := same ▸ row
    moved.2.1.center = row.2.1.center ∧ moved.2.2.total = row.2.2.total := by
  cases same
  exact ⟨rfl, rfl⟩

/-- Adopt the actual cached atlas occurrences of one face in their local word order.

Each row is selected by its original face-major prefix position. This keeps
the same states, balls and tagged observations without replaying callbacks.
-/
def faceChartRows (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount) (budget : Rational)
    (rows : DependentVector (fun index : Fin (areaWord faces).length =>
      ChartOccurrence faces views (areaOccurrence faces index) budget)) :
    DependentVector (fun index : Fin (faces face).cellWord.length =>
      ChartOccurrence faces views (faceAreaOccurrence faces face index) budget) :=
  .ofFn fun index =>
    let position := faceAreaPosition faces face index
    position.property.1 ▸ rows.get position.val

/-- Each adopted row is the complete original atlas row transported to the same face and cell. -/
theorem faceChartRows_original (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount) (budget : Rational)
    (rows : DependentVector (fun index : Fin (areaWord faces).length =>
      ChartOccurrence faces views (areaOccurrence faces index) budget))
    (index : Fin (faces face).cellWord.length) :
    (faceChartRows faces views face budget rows).get index =
      (faceAreaPosition faces face index).property.1 ▸ rows.get (faceAreaPosition faces face index).val := by
  unfold faceChartRows
  exact DependentVector.ofFn_get _ index

/-- Every adopted face row retains the corresponding original atlas ball certificate. -/
theorem faceChartRows_ball (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount) (budget : Rational)
    (rows : DependentVector (fun index : Fin (areaWord faces).length =>
      ChartOccurrence faces views (areaOccurrence faces index) budget))
    (saved : ∀ index, (rows.get index).2.1 =
      ((faces (areaOccurrence faces index).1).areaPrograms.get (areaOccurrence faces index).2).output.name.process.ball
        (rows.get index).1)
    (index : Fin (faces face).cellWord.length) :
    let moved := (faceChartRows faces views face budget rows).get index
    moved.2.1 = ((faces face).areaPrograms.get (faceAreaOccurrence faces face index).2).output.name.process.ball
      moved.1 := by
  unfold faceChartRows
  rewrite [DependentVector.ofFn_get]
  exact chartOccurrence_transport_ball faces views budget (faceAreaPosition faces face index).property.1
    (rows.get (faceAreaPosition faces face index).val) (saved (faceAreaPosition faces face index).val)

/-- Each adopted face row retains the same two numerical readings from its atlas position. -/
theorem faceChartRows_readings (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount) (budget : Rational)
    (rows : DependentVector (fun index : Fin (areaWord faces).length =>
      ChartOccurrence faces views (areaOccurrence faces index) budget))
    (index : Fin (faces face).cellWord.length) :
    let moved := (faceChartRows faces views face budget rows).get index
    let original := rows.get (faceAreaPosition faces face index).val
    moved.2.1.center = original.2.1.center ∧ moved.2.2.total = original.2.2.total := by
  unfold faceChartRows
  rewrite [DependentVector.ofFn_get]
  exact chartOccurrence_transport_totals faces views budget (faceAreaPosition faces face index).property.1
    (rows.get (faceAreaPosition faces face index).val)

/-- Every adopted row pays its original atlas chart-observation request. -/
theorem faceChartRows_paid (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (face : Fin faceCount) (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State))
    (index : Fin (faces face).cellWord.length) :
    let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
    let original := (chartTotal faces views target positive states).1
    let row := (faceChartRows faces views face budget original).get index
    Norm.Basic.normSq (row.2.1.center - (⟨row.2.2.total, 0⟩ : Canonical)) < budget := by
  let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
  let original := (chartTotal faces views target positive states).1
  have readings := faceChartRows_readings faces views face budget original index
  change Norm.Basic.normSq (((faceChartRows faces views face budget original).get index).2.1.center -
    (⟨((faceChartRows faces views face budget original).get index).2.2.total, 0⟩ : Canonical)) < budget
  rewrite [readings.1, readings.2]
  exact (chartOccurrences_paid faces views areas target positive states (faceAreaPosition faces face index).val).2

/-- The original face's selected rows pay their own signed tagged finite-total discrepancy. -/
theorem faceChartRows_totals_le (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (face : Fin faceCount) (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State)) :
    let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
    let original := (chartTotal faces views target positive states).1
    let rows := faceChartRows faces views face budget original
    let totals := faceChartTotals faces views face budget rows
    Norm.Basic.normSq (totals.1 - totals.2) ≤
      ((faces face).cellWord.length : Rational) * (((faces face).cellWord.length : Rational) * budget) := by
  let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
  let original := (chartTotal faces views target positive states).1
  let rows := faceChartRows faces views face budget original
  let positions : List (Fin (faces face).cellWord.length) := List.ofFn fun index => index
  have paid := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le positions
    (fun index => (rows.get index).2.1.center)
    (fun index => (⟨(rows.get index).2.2.total, 0⟩ : Canonical))
    (fun index _ => (faceChartRows_paid faces views areas face target positive states index).le)
  change Norm.Basic.normSq
    (Norm.Sum.Basic.gaussianSum (List.ofFn fun index => (rows.get index).2.1.center) -
      Norm.Sum.Basic.gaussianSum (List.ofFn fun index => (⟨(rows.get index).2.2.total, 0⟩ : Canonical))) ≤ _
  rewrite [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at paid
  have length : positions.length = (faces face).cellWord.length := OfFn.Basic.length_ofFn
  rewrite [length] at paid
  exact paid

/-- For one face, the selected original face rows have exactly the atlas-wide cached totals. -/
theorem faceChartRows_single_totals {parameter : Rational} (faces : Fin 1 → FaceInputs parameter)
    (views : ∀ face, (faces face).ChartArea) (budget : Rational)
    (rows : DependentVector (fun index : Fin (areaWord faces).length =>
      ChartOccurrence faces views (areaOccurrence faces index) budget)) :
    faceChartTotals faces views 0 budget (faceChartRows faces views 0 budget rows) =
      chartOccurrenceTotals faces views budget rows := by
  have size : (faces 0).cellWord.length = (areaWord faces).length := by
    have length := congrArg List.length (areaWord_single faces)
    rewrite [Purelib.Data.List.Map.length_map] at length
    exact length.symm
  have first : List.ofFn (fun index : Fin (faces 0).cellWord.length =>
      ((faceChartRows faces views 0 budget rows).get index).2.1.center) =
      List.ofFn (fun index : Fin (areaWord faces).length => (rows.get index).2.1.center) := by
    apply OfFn.Basic.ofFn_congr_size size
    intro left right equal
    have offset := (faceAreaPosition faces 0 left).property.2
    have position : (faceAreaPosition faces 0 left).val = right := Fin.ext
      ((offset.trans (Nat.zero_add left.val)).trans equal)
    have retained := (faceChartRows_readings faces views 0 budget rows left).1
    exact retained.trans (congrArg (fun index => (rows.get index).2.1.center) position)
  have last : List.ofFn (fun index : Fin (faces 0).cellWord.length =>
      (⟨((faceChartRows faces views 0 budget rows).get index).2.2.total, 0⟩ : Canonical)) =
      List.ofFn (fun index : Fin (areaWord faces).length => (⟨(rows.get index).2.2.total, 0⟩ : Canonical)) := by
    apply OfFn.Basic.ofFn_congr_size size
    intro left right equal
    have offset := (faceAreaPosition faces 0 left).property.2
    have position : (faceAreaPosition faces 0 left).val = right := Fin.ext
      ((offset.trans (Nat.zero_add left.val)).trans equal)
    have retained := (faceChartRows_readings faces views 0 budget rows left).2
    exact congrArg (fun value => (⟨value, 0⟩ : Canonical))
      (retained.trans (congrArg (fun index => (rows.get index).2.2.total) position))
  change (Norm.Sum.Basic.gaussianSum (List.ofFn fun index =>
      ((faceChartRows faces views 0 budget rows).get index).2.1.center),
    Norm.Sum.Basic.gaussianSum (List.ofFn fun index =>
      (⟨((faceChartRows faces views 0 budget rows).get index).2.2.total, 0⟩ : Canonical))) =
    (Norm.Sum.Basic.gaussianSum ((List.ofFn fun index : Fin (areaWord faces).length => index).map
      fun index => (rows.get index).2.1.center),
    Norm.Sum.Basic.gaussianSum ((List.ofFn fun index : Fin (areaWord faces).length => index).map
      fun index => (⟨(rows.get index).2.2.total, 0⟩ : Canonical)))
  rewrite [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn, first, last]
  rfl

/-- Assemble the original face-word state and ball from the supplied cached chart rows. -/
def faceChartBallSpine (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount) (budget : Rational)
    (rows : DependentVector (fun index : Fin (faces face).cellWord.length =>
      ChartOccurrence faces views (faceAreaOccurrence faces face index) budget))
    (saved : ∀ index, (rows.get index).2.1 =
      ((faces face).areaPrograms.get (faceAreaOccurrence faces face index).2).output.name.process.ball
        (rows.get index).1) :
    Additive.Sum.BallSpine ((faces face).cellWord.map (fun cell => ((faces face).areaPrograms.get cell).output)) :=
  Additive.Sum.BallSpine.ofWord (fun cell => ((faces face).areaPrograms.get cell).output) (faces face).cellWord
    (fun index => ⟨(rows.get index).1, ⟨(rows.get index).2.1, saved index⟩⟩)

/-- The original face ball spine consists of the supplied original cached rows and their state certificates. -/
theorem faceChartBallSpine_original
    (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount) (budget : Rational)
    (rows : DependentVector (fun index : Fin (faces face).cellWord.length =>
      ChartOccurrence faces views (faceAreaOccurrence faces face index) budget))
    (saved : ∀ index, (rows.get index).2.1 =
      ((faces face).areaPrograms.get (faceAreaOccurrence faces face index).2).output.name.process.ball
        (rows.get index).1) :
    faceChartBallSpine faces views face budget rows saved =
      Additive.Sum.BallSpine.ofWord (fun cell => ((faces face).areaPrograms.get cell).output)
        (faces face).cellWord (fun index => ⟨(rows.get index).1, ⟨(rows.get index).2.1, saved index⟩⟩) := by rfl

/-- The assembled face ball reads the same cached occurrence-centre total. -/
theorem faceChartBallSpine_center (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount) (budget : Rational)
    (rows : DependentVector (fun index : Fin (faces face).cellWord.length =>
      ChartOccurrence faces views (faceAreaOccurrence faces face index) budget))
    (saved : ∀ index, (rows.get index).2.1 =
      ((faces face).areaPrograms.get (faceAreaOccurrence faces face index).2).output.name.process.ball
        (rows.get index).1) :
    let spine := faceChartBallSpine faces views face budget rows saved
    (spine.ball ((faces face).cellWord.map (fun cell => ((faces face).areaPrograms.get cell).output))).center =
      (faceChartTotals faces views face budget rows).1 := by
  let heads := fun cell => ((faces face).areaPrograms.get cell).output
  let entries : (index : Fin (faces face).cellWord.length) →
      (state : (heads ((faces face).cellWord[index.val]'index.isLt)).name.process.State) ×
        {ball : Enclosure.Ball //
          ball = (heads ((faces face).cellWord[index.val]'index.isLt)).name.process.ball state} :=
    fun index => ⟨(rows.get index).1, ⟨(rows.get index).2.1, saved index⟩⟩
  exact (Additive.Sum.BallSpine.ball_center _ (Additive.Sum.BallSpine.ofWord heads _ entries)).trans
    (congrArg Norm.Sum.Basic.gaussianSum (Additive.Sum.BallSpine.ofWord_centers heads _ entries))

/-- Compare a saved face area observation with the same cached original chart occurrence balls.

The original face area comparison, cell word and chronological state are
retained. The assembled second state consumes each supplied row and its
cached ball once, then the two whole states are independently refined.
-/
def faceChartCompare (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount) (budget : Rational)
    (rows : DependentVector (fun index : Fin (faces face).cellWord.length =>
      ChartOccurrence faces views (faceAreaOccurrence faces face index) budget))
    (saved : ∀ index, (rows.get index).2.1 =
      ((faces face).areaPrograms.get (faceAreaOccurrence faces face index).2).output.name.process.ball
        (rows.get index).1)
    (state : (faces face).area.area.name.process.State) (ball : Enclosure.Ball)
    (ballOriginal : ball = (faces face).area.area.name.process.ball state)
    (target : Rational) (positive : 0 < target) :=
  let input := faces face
  let word := input.cellWord.map (fun cell => (input.areaPrograms.get cell).output)
  let spine := faceChartBallSpine faces views face budget rows saved
  spine.compareWhole word input.area.area input.area_word state ball ballOriginal target positive

/-- A retained atlas total keeps each original occurrence's state-ball certificate. -/
theorem retainedChartTotal_ball (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State))
    (retained : {value : _ // value = chartTotal faces views target positive states})
    (index : Fin (areaWord faces).length) :
    (retained.val.1.get index).2.1 =
      ((faces (areaOccurrence faces index).1).areaPrograms.get (areaOccurrence faces index).2).output.name.process.ball
        (retained.val.1.get index).1 := by
  cases retained with
  | mk value original =>
      cases original
      exact (chartOccurrences_original faces views target positive states index).2.1

/-- Compare an already retained atlas total with an original face whole.

The supplied complete cache is consumed directly. Its selected face rows follow
the original face-major positions; the caller keeps that same cache alongside
the returned independent-refinement payment.
-/
@[noinline] def faceChartCompareOfTotal (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount)
    (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State))
    (retained : {value : _ // value = chartTotal faces views target positive states})
    (state : (faces face).area.area.name.process.State) (ball : Enclosure.Ball)
    (ballOriginal : ball = (faces face).area.area.name.process.ball state)
    (semanticTarget : Rational) (semanticPositive : 0 < semanticTarget) :
    let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
    let rows := faceChartRows faces views face budget retained.val.1
    let saved := faceChartRows_ball faces views face budget retained.val.1
      (retainedChartTotal_ball faces views target positive states retained)
    let word := (faces face).cellWord.map (fun cell => ((faces face).areaPrograms.get cell).output)
    let spine := faceChartBallSpine faces views face budget rows saved
    Additive.Sum.CenterPayment (faces face).area.area state
      (spine.wholeState word (faces face).area.area (faces face).area_word)
      ball (spine.ball word) semanticTarget semanticPositive :=
  let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
  let rows := faceChartRows faces views face budget retained.val.1
  let saved := faceChartRows_ball faces views face budget retained.val.1
    (retainedChartTotal_ball faces views target positive states retained)
  faceChartCompare faces views face budget rows saved state ball ballOriginal semanticTarget semanticPositive

/-- Construct an atlas chart total once and retain it with the same face comparison. -/
@[noinline] def faceChartComparison (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount)
    (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State))
    (state : (faces face).area.area.name.process.State) (ball : Enclosure.Ball)
    (ballOriginal : ball = (faces face).area.area.name.process.ball state)
    (semanticTarget : Rational) (semanticPositive : 0 < semanticTarget) :=
  let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
  let total := chartTotal faces views target positive states
  let rows := faceChartRows faces views face budget total.1
  let saved := faceChartRows_ball faces views face budget total.1
    (fun index => (chartOccurrences_original faces views target positive states index).2.1)
  let payment := faceChartCompare faces views face budget rows saved state ball ballOriginal
    semanticTarget semanticPositive
  (total, rows, payment)

/-- The comparison retains the complete original atlas cache and its selected original face rows. -/
theorem faceChartComparison_original (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (face : Fin faceCount)
    (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State))
    (state : (faces face).area.area.name.process.State) (ball : Enclosure.Ball)
    (ballOriginal : ball = (faces face).area.area.name.process.ball state)
    (semanticTarget : Rational) (semanticPositive : 0 < semanticTarget) :
    let result := faceChartComparison faces views face target positive states state ball ballOriginal
      semanticTarget semanticPositive
    let total := chartTotal faces views target positive states
    result.1 = total ∧
      result.2.1 = faceChartRows faces views face (Additive.Sum.occurrenceTarget target (areaWord faces)) total.1 :=
  ⟨rfl, rfl⟩

/-- Pay the original face whole against the signed tagged total of its selected original rows.

The face rows are a position-preserving slice of the same retained atlas
cache. Their signed total is local to this face; it is not identified with
the global atlas total or with another face's observations.
-/
theorem faceChartComparison_paid (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (face : Fin faceCount) (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State))
    (state : (faces face).area.area.name.process.State) (ball : Enclosure.Ball)
    (ballOriginal : ball = (faces face).area.area.name.process.ball state)
    (semanticTarget : Rational) (semanticPositive : 0 < semanticTarget) :
    let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
    let result := faceChartComparison faces views face target positive states state ball ballOriginal
      semanticTarget semanticPositive
    let totals := faceChartTotals faces views face budget result.2.1
    Norm.Basic.normSq (ball.center - totals.2) ≤
      2 * (result.2.2.bound + (faces face).cellWord.length * ((faces face).cellWord.length * budget)) := by
  let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
  let total := chartTotal faces views target positive states
  let rows := faceChartRows faces views face budget total.1
  let saved := faceChartRows_ball faces views face budget total.1
    (fun index => (chartOccurrences_original faces views target positive states index).2.1)
  let payment := faceChartCompare faces views face budget rows saved state ball ballOriginal
    semanticTarget semanticPositive
  let totals := faceChartTotals faces views face budget rows
  have first := payment.paid
  rewrite [payment.residual_eq] at first
  have center := faceChartBallSpine_center faces views face budget rows saved
  change Norm.Basic.normSq (ball.center -
    ((faceChartBallSpine faces views face budget rows saved).ball
      ((faces face).cellWord.map (fun cell => ((faces face).areaPrograms.get cell).output))).center) ≤ _ at first
  rewrite [center] at first
  have last := faceChartRows_totals_le faces views areas face target positive states
  exact (Norm.Bounds.normSq_sub_le_via ball.center totals.1 totals.2).trans
    (Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Purelib.Data.Rat.Fraction.Order.Arithmetic.add_le_add_direct first last) (by decide))

/-- An adopted original atlas cache pays the selected face's signed tagged total. -/
theorem faceChartCompareOfTotal_paid (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (face : Fin faceCount) (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State))
    (retained : {value : _ // value = chartTotal faces views target positive states})
    (state : (faces face).area.area.name.process.State) (ball : Enclosure.Ball)
    (ballOriginal : ball = (faces face).area.area.name.process.ball state)
    (semanticTarget : Rational) (semanticPositive : 0 < semanticTarget) :
    let budget := Additive.Sum.occurrenceTarget target (areaWord faces)
    let rows := faceChartRows faces views face budget retained.val.1
    let payment := faceChartCompareOfTotal faces views face target positive states retained state ball ballOriginal
      semanticTarget semanticPositive
    let totals := faceChartTotals faces views face budget rows
    Norm.Basic.normSq (ball.center - totals.2) ≤
      2 * (payment.bound + (faces face).cellWord.length * ((faces face).cellWord.length * budget)) := by
  cases retained with
  | mk value original =>
      cases original
      exact faceChartComparison_paid faces views areas face target positive states state ball ballOriginal
        semanticTarget semanticPositive

/-- Read the retained physical composite map for the same original face and native cell label. -/
@[expose] def chartAreaMap (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (cell : AreaCell faces) : RationalMap :=
  ((views cell.1).cells cell.2).composite.map

/-- A selected physical composite preimage reads the same original model residual in its genuine chart coordinate.

The original parameter, family and signed determinant remain those of the
retained native programme. Actual chart jets derive the physical integrand;
the independent geometric chart inverse identifies its displayed physical
coordinate. This is a pointwise reading, not integral multiplicity.
-/
theorem chart_preimage_residual {Ambient : Type*}
    (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    {position : Fin faceCount → Point Rational → Ambient} {coordinates : Fin faceCount → Ambient → Point Rational}
    {domains : Fin faceCount → Point Rational → Prop} {regions : Fin faceCount → Ambient → Prop}
    (charts : ∀ face, Chart (position face) (coordinates face) (domains face) (regions face))
    (imageInside : ∀ cell : AreaCell faces, cell ∈ areaWord faces → ∀ point : Point Rational,
      (areaBox faces cell).Contains ⟨point.x, point.y⟩ →
        (domains cell.1) ((chartAreaMap faces views cell).eval point))
    {face : Fin faceCount} {ambient : Ambient}
    (saved : CellPreimage position (fun cell : AreaCell faces => cell.1) (areaBox faces) (chartAreaMap faces views)
      (areaWord faces) face ambient) (depth : Nat) :
    let cell := saved.1
    let point := saved.2.val
    (-((views cell.1).cells cell.2).orientation.sign *
        ((views cell.1).cells cell.2).physical.scaled.curvatureCoefficient.eval
          (Point.environment (coordinates cell.1 ambient)) *
        ((views cell.1).cells cell.2).composite.expressions.determinant.eval (Point.environment point) -
      (Sparse.sub (Sparse.derivative 0 ((faces cell.1).vertical cell.2 depth))
        (Sparse.derivative 1 ((faces cell.1).horizontal cell.2 depth))).eval (Point.environment point)) ^ 2 ≤
      quarterRadius ((faces cell.1).areaScales cell.2) depth := by
  let cell := saved.1
  let point := saved.2.val
  have inside := imageInside cell saved.2.property.1 point saved.2.property.2.2.1
  have image : position cell.1 ((chartAreaMap faces views cell).eval point) = ambient :=
    (congrArg (fun index => position index ((chartAreaMap faces views cell).eval point)) saved.2.property.2.1).trans
      saved.2.property.2.2.2.2
  have actual : (chartAreaMap faces views cell).eval point = coordinates cell.1 ambient :=
    ((charts cell.1).coordinates_position _ inside).symm.trans (congrArg (coordinates cell.1) image)
  have paid := (chart_integrates faces views areas cell.1 cell.2).residual depth
    (⟨point.x, point.y⟩ : Canonical) saved.2.property.2.2.1
  change (-((views cell.1).cells cell.2).orientation.sign *
    ((views cell.1).cells cell.2).physical.scaled.curvatureCoefficient.eval
      (Point.environment ((chartAreaMap faces views cell).eval point)) *
      ((views cell.1).cells cell.2).composite.expressions.determinant.eval (Point.environment point) -
    (Sparse.sub (Sparse.derivative 0 ((faces cell.1).vertical cell.2 depth))
      (Sparse.derivative 1 ((faces cell.1).horizontal cell.2 depth))).eval (Point.environment point)) ^ 2 ≤ _ at paid
  rewrite [actual] at paid
  exact paid

/-- Compare the original chart-cell area output with an independently integrated reference on the same box.

The retained chart-source bank supplies its actual area programme and signed
physical integrand. The independent reference family, programme, output and
geometric view remain supplied owners. Their whole-box residuals prove the
comparison; no global region equality or change-of-variables premise is used.
-/
def chart_reference_sameBox (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (face : Fin faceCount) (cell : Fin (faces face).cellCount)
    {referenceHorizontal referenceVertical : Nat → Sparse Rational 2}
    (referenceFamily : Family (box := (faces face).boxes cell) referenceHorizontal referenceVertical)
    (referenceScale : Rational) (referenceProgram : CachedProgram)
    (reference : Family.Integrates referenceFamily
      (fun point => -((views face).cells cell).orientation.sign *
        ((views face).cells cell).physical.scaled.curvatureCoefficient.eval
          (Point.environment (((views face).cells cell).composite.map.eval ⟨point.re, point.im⟩)) *
        ((views face).cells cell).composite.expressions.determinant.eval
          (fun component => if component.val = 0 then point.re else point.im)) referenceScale referenceProgram)
    (referenceOutput : CoherentNamed) (nativeView referenceView : GeometricApproximation)
    (referenceOriginal : referenceOutput = referenceProgram.output)
    (nativeViewOriginal : nativeView = ((faces face).areaPrograms.get cell).geometric)
    (referenceViewOriginal : referenceView = referenceProgram.geometric)
    (nativeCompared : NamedEquivalent ((areas.get face).val.bank.get cell).1.name nativeView.toApproximation.toNamed)
    (referenceCompared : NamedEquivalent referenceOutput.name referenceView.toApproximation.toNamed)
    (nativeComparedOriginal : nativeCompared =
      ((faces face).areaPrograms.get cell).output_equivalent_geometric_ofObservations
      ((areas.get face).val.bank.get cell).area nativeView
      (Family.SourceComparison.area_eq ((areas.get face).val.bank.get cell)) nativeViewOriginal)
    (referenceComparedOriginal : referenceCompared = referenceProgram.output_equivalent_geometric_ofObservations
      referenceOutput referenceView referenceOriginal referenceViewOriginal) :
    NamedEquivalent ((faces face).areaPrograms.get cell).output.name referenceOutput.name := by
  let kept := (areas.get face).val.bank.get cell
  have compared := (chart_integrates faces views areas face cell).output_equivalent_ofObservations reference
    kept.area referenceOutput nativeView referenceView (Family.SourceComparison.area_eq kept) referenceOriginal
    nativeViewOriginal referenceViewOriginal nativeCompared referenceCompared nativeComparedOriginal
    referenceComparedOriginal
  exact Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name referenceOutput.name)
    compared (Family.SourceComparison.area_eq kept)

end Faces

namespace FaceInputs

/-- The original curvature head compares with the negative of the independently retained reference cell word.

Every per-cell comparison uses the original area programme in the unchanged
active word. Both the face's retained area whole and supplied reference
whole keep their literal fold equations; no global source relation is given.
-/
def curvature_reference_word (input : FaceInputs parameter)
    (referenceHeads : Fin input.cellCount → CoherentNamed) (referenceWhole : CoherentNamed)
    (referenceOriginal : referenceWhole = Additive.Sum.sumList (input.cellWord.map referenceHeads))
    (compared : ∀ cell, NamedEquivalent (input.areaPrograms.get cell).output.name (referenceHeads cell).name) :
    NamedEquivalent input.curvatureHead.name (CoherentNamed.neg referenceWhole).name := by
  let nativeHeads := fun cell => (input.areaPrograms.get cell).output
  let unit := CoherentNamed.Coherence.exact 1
  let whole := Additive.Sum.scaled_ofObservations referenceHeads nativeHeads unit
    (fun cell => (compared cell).trans (Arithmetic.Mul.coherentMul_one_left (referenceHeads cell)).symm)
    input.cellWord referenceWhole input.area.area referenceOriginal input.area_word
  have areas : NamedEquivalent input.area.area.name referenceWhole.name :=
    whole.trans (Arithmetic.Mul.coherentMul_one_left referenceWhole)
  have negative := Additive.coherentNeg_respects input.area.area referenceWhole areas
  exact Eq.ndrec (motive := fun head : CoherentNamed =>
    NamedEquivalent head.name (CoherentNamed.neg referenceWhole).name) negative input.curvature_area.symm

end FaceInputs

namespace FaceInputs

open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison
open Purelib.RationalFunctions.Curve (RationalCurve)

universe u v

/-- The original finite mesh vertex count of either retained physical face route. -/
@[expose] def vertexCount (input : FaceInputs parameter) : Nat :=
  match input with
  | .inl retained => retained.filling.mesh.vertexCount
  | .inr retained => retained.filling.mesh.vertexCount

/-- The same original mesh-cell vector, with its original vertex and cell indices. -/
@[expose] def meshCells (input : FaceInputs parameter) :
    VectorData (IndexedQuadrilateral input.vertexCount) input.cellCount :=
  match input with
  | .inl retained => retained.filling.mesh.meshCells
  | .inr retained => retained.filling.mesh.meshCells

/-- Read the original walk's ordered side occurrences followed by its retained collapsed sides. -/
@[expose] def boundaryOccurrences (input : FaceInputs parameter) : List (Fin input.cellCount × Fin 4) :=
  match input with
  | .inl retained =>
      retained.filling.walk.walk.readSteps retained.filling.walk.active ++ retained.filling.incidence.collapsed
  | .inr retained =>
      retained.filling.walk.walk.readSteps retained.filling.walk.active ++ retained.filling.incidence.collapsed

/-- The physical face has one original cell-side occurrence at every coarse side. -/
@[expose] def SingletonSides (input : FaceInputs parameter) : Prop :=
  match input with
  | .inl _ => True
  | .inr (kind := kind) _ => kind = .singleton

/-- Read all original cell sides of one of the three directed coarse face sides. -/
@[expose] def activeBoundarySides (input : FaceInputs parameter) (position : Fin 3) :
    List (Fin input.cellCount × Fin 4) :=
  match input with
  | .inl retained => [retained.alignment.labels position]
  | .inr retained => retained.boundarySides position

/-- Read the original cell side when the coarse side has exactly one retained occurrence. -/
@[expose] def activeBoundaryLabel (input : FaceInputs parameter) : input.SingletonSides → Fin 3 →
    Fin input.cellCount × Fin 4 :=
  match input with
  | .inl retained => fun _ => retained.alignment.labels
  | .inr (kind := .singleton) retained => fun _ => retained.alignment.labels
  | .inr (kind := .grouped) _ => fun impossible => nomatch impossible

/-- The original group of a singleton face reads its unique original cell-side occurrence. -/
theorem activeBoundarySides_singleton (input : FaceInputs parameter) (single : input.SingletonSides)
    (position : Fin 3) : input.activeBoundarySides position = [input.activeBoundaryLabel single position] := by
  cases input with
  | inl _ => rfl
  | inr retained =>
      cases single
      rfl

/-- Read the distinct original list of physically collapsed boundary occurrences. -/
@[expose] def collapsedBoundary (input : FaceInputs parameter) : List (Fin input.cellCount × Fin 4) :=
  match input with
  | .inl retained => retained.filling.incidence.collapsed
  | .inr retained => retained.filling.incidence.collapsed

/-- The original face word enumerates its three directed groups in corner order and keeps the collapsed tail. -/
theorem boundaryOccurrences_eq (input : FaceInputs parameter) :
    input.boundaryOccurrences =
      ((List.ofFn fun position : Fin 3 => position).flatMap input.activeBoundarySides) ++ input.collapsedBoundary := by
  let positions := List.ofFn fun position : Fin 3 => position
  have singleton {α : Type} (labels : Fin 3 → α) :
      positions.flatMap (fun position => [labels position]) = List.ofFn labels := by
    change [labels 0, labels 1, labels 2] = List.ofFn labels
    rfl
  cases input with
  | inl retained =>
      exact congrArg (fun word => word ++ retained.filling.incidence.collapsed)
        (retained.alignment.walkOriginal.trans (singleton retained.alignment.labels).symm)
  | inr retained =>
      rename_i kind
      cases kind with
      | singleton =>
          exact congrArg (fun word => word ++ retained.filling.incidence.collapsed)
            (retained.walkOriginal.trans (singleton retained.alignment.labels).symm)
      | grouped =>
          exact congrArg (fun word => word ++ retained.filling.incidence.collapsed)
            retained.alignment.walkReadback

/-- Read the original ordered internal side pairs of either retained physical face. -/
@[expose] def seamPairs (input : FaceInputs parameter) :
    List ((Fin input.cellCount × Fin 4) × (Fin input.cellCount × Fin 4)) :=
  match input with
  | .inl retained => retained.filling.incidence.pairs
  | .inr retained => retained.filling.incidence.pairs

/-- The original mesh occurrences split into the original boundary word and internal side pairs. -/
theorem boundary_incidence (input : FaceInputs parameter) :
    List.Perm (occurrences input.meshCells input.cellWord)
      (input.boundaryOccurrences ++ input.seamPairs.flatMap (fun pair => [pair.1, pair.2])) := by
  cases input with
  | inl retained => exact retained.filling.incidence.incidence
  | inr retained => exact retained.filling.incidence.incidence

/-- The original native curve bank of either retained physical face. -/
@[expose] def cellCurves (input : FaceInputs parameter) :
    VectorData (VectorData RationalCurve 4) input.cellCount :=
  match input with
  | .inl retained => retained.filling.mesh.cellCurves
  | .inr retained => retained.filling.mesh.cellCurves

/-- The original native differentials retain the same cell-curve owners. -/
@[expose] def cellDifferentials (input : FaceInputs parameter) :
    Family.SourceComparison.Differentials input.cellCurves :=
  match input with
  | .inl retained => retained.filling.mesh.cellDifferentials
  | .inr retained => retained.filling.mesh.cellDifferentials

/-- The original singleton label identifies the physical side with its actual cell point and signed first jet. -/
theorem activeBoundaryLabel_geometry (input : FaceInputs parameter) (single : input.SingletonSides) (position : Fin 3)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let label := input.activeBoundaryLabel single position
    (input.sideCurves position).point time = ((input.cellCurves.get label.1).get label.2).point time ∧
      (input.sideData position).tangent time = ((input.cellDifferentials.get label.1).get label.2).tangent time := by
  cases input with
  | inl retained =>
      exact ⟨retained.alignment.cellPoint position time lower upper,
        retained.alignment.cellTangent position time lower upper⟩
  | inr retained =>
      cases single
      exact ⟨retained.alignment.cellPoint position time lower upper,
        retained.alignment.cellTangent position time lower upper⟩

/-- Every retained internal pair has the original native reversed curve and tangent.

The original cell vector, curve and differential banks, and ordered seam pairs remain unchanged.
-/
theorem seam_opposite (input : FaceInputs parameter) :
    ∀ pair ∈ input.seamPairs,
      Family.SourceComparison.Opposite input.meshCells input.cellCurves input.cellDifferentials pair := by
  cases input with
  | inl retained => exact retained.filling.incidence.seamOpposite
  | inr retained => exact retained.filling.incidence.seamOpposite

/-- Genuine sewn boundary refinement compares the original face curvature and an independent reference bank.

The first source bank may carry physically reframed side programmes, but its
area programmes and active cell word are exactly the original face owners.
The saved refinement cache is indexed by its actual original factory, shared
form admissions, observations, incidence, opposite jets and path geometry.
The original face, both cached parents and saved own-period quotients are
adopted; no source, programme, observation, quotient or aggregate is prepared.
Physical partition and exact per-row frame-factory provenance remain client
obligations for these same retained banks.
-/
def curvature_reference_sewn (input : FaceInputs parameter)
    {lastVertexCount lastCount : Nat}
    (lastCells : VectorData (IndexedQuadrilateral lastVertexCount) lastCount)
    {lastAreas : VectorData CachedProgram lastCount}
    {firstPrograms : VectorData (VectorData RefinementProgram 4) input.cellCount}
    {lastPrograms : VectorData (VectorData RefinementProgram 4) lastCount}
    {firstLocals : Bank input.areaPrograms firstPrograms} {lastLocals : Bank lastAreas lastPrograms}
    {lastIndices : List (Fin lastCount)}
    (first : SumComparison firstLocals input.cellWord) (last : SumComparison lastLocals lastIndices)
    (forms : VectorData (RationalFunction 2) 2)
    (firstCurves : VectorData (VectorData RationalCurve 4) input.cellCount)
    (lastCurves : VectorData (VectorData RationalCurve 4) lastCount)
    (firstDifferentials : Differentials firstCurves) (lastDifferentials : Differentials lastCurves)
    (firstAdmitted : ∀ cell side, ((firstPrograms.get cell).get side).Admits
      (RationalForm.coefficient forms ((firstCurves.get cell).get side) ((firstDifferentials.get cell).get side)))
    (lastAdmitted : ∀ cell side, ((lastPrograms.get cell).get side).Admits
      (RationalForm.coefficient forms ((lastCurves.get cell).get side) ((lastDifferentials.get cell).get side)))
    (firstObservations : ∀ cell side, ((firstPrograms.get cell).get side).Observation)
    (lastObservations : ∀ cell side, ((lastPrograms.get cell).get side).Observation)
    (firstHeads : VectorData (VectorData CoherentNamed 4) input.cellCount)
    (lastHeads : VectorData (VectorData CoherentNamed 4) lastCount)
    (firstHeadOriginal : ∀ cell side, (firstHeads.get cell).get side = ((firstPrograms.get cell).get side).output)
    (lastHeadOriginal : ∀ cell side, (lastHeads.get cell).get side = ((lastPrograms.get cell).get side).output)
    (firstOuter : List (Fin input.cellCount × Fin 4)) (lastOuter : List (Fin lastCount × Fin 4))
    (firstPairs : List ((Fin input.cellCount × Fin 4) × (Fin input.cellCount × Fin 4)))
    (lastPairs : List ((Fin lastCount × Fin 4) × (Fin lastCount × Fin 4)))
    (firstIncidence : List.Perm (occurrences input.meshCells input.cellWord)
      (firstOuter ++ firstPairs.flatMap (fun pair => [pair.1, pair.2])))
    (lastIncidence : List.Perm (occurrences lastCells lastIndices)
      (lastOuter ++ lastPairs.flatMap (fun pair => [pair.1, pair.2])))
    (firstOpposite : ∀ pair ∈ firstPairs, Opposite input.meshCells firstCurves firstDifferentials pair)
    (lastOpposite : ∀ pair ∈ lastPairs, Opposite lastCells lastCurves lastDifferentials pair)
    (firstOutput lastOutput : CoherentNamed)
    (firstOutputOriginal : firstOutput = RefinementProgram.outputSum (firstOuter.map (occurrenceProgram firstPrograms)))
    (lastOutputOriginal : lastOutput = RefinementProgram.outputSum (lastOuter.map (occurrenceProgram lastPrograms)))
    {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    (starts : Fin firstOuter.length → Point) (vertices : Fin firstOuter.length → List Point)
    (paths : ∀ index, Data.List.Path Step Included (starts index) (vertices index))
    (read : Fin firstOuter.length → ∀ {a b}, Step a b → Fin lastCount × Fin 4)
    (wordOriginal : lastOuter = (List.ofFn (fun index : Fin firstOuter.length => index)).flatMap
      (fun index => (paths index).readSteps (read index)))
    (coordinate : Fin firstOuter.length → Point → Rational)
    (maps tangents : ∀ index, Fin (vertices index).length → Rational → Rational)
    (initial : ∀ index step, maps index step 0 = coordinate index ((paths index).sourceIndex step))
    (finish : ∀ index step, maps index step 1 = coordinate index ((paths index).targetIndex step))
    (inside : ∀ index step time, 0 ≤ time → time ≤ 1 → 0 ≤ maps index step time ∧ maps index step time ≤ 1)
    (tangentBounds displacementBounds remainderBounds : ∀ index, Fin (vertices index).length → Rational)
    (tangent_le : ∀ index step time, 0 ≤ time → time ≤ 1 →
      (tangents index step time) ^ 2 ≤ tangentBounds index step)
    (displacement : ∀ index step x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps index step x - maps index step y) ^ 2 ≤ displacementBounds index step * (x - y) ^ 2)
    (remainder : ∀ index step x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps index step x - maps index step y - tangents index step y * (x - y)) ^ 2 ≤
        remainderBounds index step * (x - y) ^ 4)
    (points : ∀ index step time, 0 ≤ time → time ≤ 1 →
      let target := read index ((paths index).step step)
      let source := firstOuter[index.val]'index.isLt
      ((lastCurves.get target.1).get target.2).point time =
        ((firstCurves.get source.1).get source.2).point (maps index step time))
    (tangent : ∀ index step time, 0 ≤ time → time ≤ 1 →
      let target := read index ((paths index).step step)
      let source := firstOuter[index.val]'index.isLt
      ((lastDifferentials.get target.1).get target.2).tangent time =
        ((firstDifferentials.get source.1).get source.2).tangent (maps index step time) *
          (⟨tangents index step time, 0⟩ : Canonical))
    (firstEndpoint : ∀ index, coordinate index (starts index) = 0)
    (lastEndpoint : ∀ index, coordinate index (paths index).terminal = 1)
    (stages : ∀ (index : Fin firstOuter.length) depth, RefinementProgram.PrimitiveStage
      (occurrenceProgram firstPrograms (firstOuter[index.val]'index.isLt)) depth)
    (folds : ∀ index, Coherent.Additive.Sum.ObservedFold
      (fun step => (lastObservations (read index ((paths index).step step)).1
        (read index ((paths index).step step)).2).output)
      (fun step => (lastObservations (read index ((paths index).step step)).1
        (read index ((paths index).step step)).2).geometric) (paths index).positions)
    (sewn :
      (retainedFirst : {value : SumComparison firstLocals input.cellWord // value = first}) ×
        (retainedLast : {value : SumComparison lastLocals lastIndices // value = last}) ×
          NamedEquivalent retainedFirst.val.area.name retainedLast.val.area.name)
    (_sewnOriginal : sewn = Family.SourceComparison.compare_sewn_refinement input.meshCells lastCells first last forms
    firstCurves lastCurves firstDifferentials lastDifferentials firstAdmitted lastAdmitted
    firstObservations lastObservations firstHeads lastHeads firstHeadOriginal lastHeadOriginal
    firstOuter lastOuter firstPairs lastPairs firstIncidence lastIncidence firstOpposite lastOpposite
    firstOutput lastOutput firstOutputOriginal lastOutputOriginal starts vertices paths read wordOriginal
    coordinate maps tangents initial finish inside tangentBounds displacementBounds remainderBounds
    tangent_le displacement remainder points tangent firstEndpoint lastEndpoint stages folds)
    (nativeQuotient : Quotient input.curvatureHead input.periodView.1)
    (referenceQuotient : Quotient (CoherentNamed.neg last.area) input.periodView.1) :
    {retainedFace : FaceInputs parameter // retainedFace = input} ×
      {value : Family.SourceComparison.SumComparison firstLocals input.cellWord // value = first} ×
      {value : Family.SourceComparison.SumComparison lastLocals lastIndices // value = last} ×
        NamedEquivalent input.curvatureHead.name (CoherentNamed.neg last.area).name ×
          NamedEquivalent nativeQuotient.output.name referenceQuotient.output.name := by
  have areaOriginal : first.area = input.area.area :=
    (Family.SourceComparison.SumComparison.area_eq first).trans
      ((Family.SourceComparison.Bank.area_word_eq firstLocals input.cellWord).trans input.area_word.symm)
  have firstOriginal : sewn.1.val.area = input.area.area :=
    (congrArg (fun value : Family.SourceComparison.SumComparison firstLocals input.cellWord => value.area)
      sewn.1.property).trans areaOriginal
  have lastOriginal : sewn.2.1.val.area = last.area :=
    congrArg (fun value : Family.SourceComparison.SumComparison lastLocals lastIndices => value.area)
      sewn.2.1.property
  have areas : NamedEquivalent input.area.area.name last.area.name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name last.area.name)
      (Eq.ndrec (motive := fun head : CoherentNamed =>
        NamedEquivalent sewn.1.val.area.name head.name) sewn.2.2 lastOriginal) firstOriginal
  have signed := Additive.coherentNeg_respects input.area.area last.area areas
  have curvature : NamedEquivalent input.curvatureHead.name (CoherentNamed.neg last.area).name :=
    Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent head.name (CoherentNamed.neg last.area).name) signed input.curvature_area.symm
  exact ⟨⟨input, rfl⟩, sewn.1, sewn.2.1, curvature,
    nativeQuotient.respects referenceQuotient (NamedEquivalent.refl _) curvature⟩

end FaceInputs

namespace Faces

open Purelib.Topology.Surface.Triangulation (Incidence Slot)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {parameters : Fin faceCount → Rational}

/-- Read the original atlas cell-side group at the same bounded coarse corner. -/
@[expose] def activeCellSides (faces : ∀ face, FaceInputs (parameters face)) (corner : Corner owner) :
    List (AreaCell faces × Fin 4) :=
  ((faces corner.face).activeBoundarySides corner.position).map (fun side => (⟨corner.face, side.1⟩, side.2))

/-- Read the original atlas cell and side at a coarse corner of a singleton family. -/
@[expose] def activeCellSide (faces : ∀ face, FaceInputs (parameters face))
    (single : ∀ face, (faces face).SingletonSides) (corner : Corner owner) : AreaCell faces × Fin 4 :=
  let original := (faces corner.face).activeBoundaryLabel (single corner.face) corner.position
  (⟨corner.face, original.1⟩, original.2)

/-- The actual grouped projection agrees with the original singleton projection on every such face. -/
theorem activeCellSides_singleton (faces : ∀ face, FaceInputs (parameters face))
    (single : ∀ face, (faces face).SingletonSides) (corner : Corner owner) :
    activeCellSides faces corner = [activeCellSide faces single corner] := by
  unfold activeCellSides
  rw [(faces corner.face).activeBoundarySides_singleton]
  rfl

/-- Read the original cell side of a bounded boundary step of a singleton family. -/
@[expose] def boundaryActiveCellSide (faces : ∀ face, FaceInputs (parameters face))
    (single : ∀ face, (faces face).SingletonSides)
    {gluing : Gluing owner} (checked : Incidence gluing) {first last : Fin vertexCount}
    (step : Incidence.BoundaryStep owner first last) : AreaCell faces × Fin 4 :=
  activeCellSide faces single (checked.boundaryCorner step.val)

/-- The original singleton dependent walk reads its actual original atlas exterior side word. -/
theorem boundaryPath_cellSides (faces : ∀ face, FaceInputs (parameters face))
    (single : ∀ face, (faces face).SingletonSides)
    {gluing : Gluing owner} (checked : Incidence gluing) {first last : Fin vertexCount}
    (original : PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish owner.boundary first last) :
    (Incidence.boundaryPath original).readSteps (boundaryActiveCellSide faces single checked) =
      checked.boundaryCorners.map (activeCellSide faces single) := by
  let read (index : Fin owner.boundary.length) := activeCellSide faces single (checked.boundaryCorner index)
  change (Incidence.boundaryPath original).readSteps (fun step => read step.val) = _
  apply (Path.map_readSteps (fun step => step.val) read (Incidence.boundaryPath original)).symm.trans
  rw [Incidence.boundaryPath_indices, checked.boundaryCorners_original, OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn]
  rfl

/-- The original local exterior word reads the directed groups and the separate collapsed tail. -/
theorem boundaryCellSides_face (faces : ∀ face, FaceInputs (parameters face)) (face : Fin faceCount) :
    (faces face).boundaryOccurrences.map (fun side => ((⟨face, side.1⟩ : AreaCell faces), side.2)) =
      ((Corner.faceEnumeration owner face).flatMap (activeCellSides faces)) ++
        (faces face).collapsedBoundary.map (fun side => (⟨face, side.1⟩, side.2)) := by
  let sides := (faces face).activeBoundarySides
  let qualify (side : Fin (faces face).cellCount × Fin 4) : AreaCell faces × Fin 4 :=
    (⟨face, side.1⟩, side.2)
  have mapped (positions : List (Fin 3)) :
      (positions.flatMap sides).map qualify =
        positions.flatMap (fun position => (sides position).map qualify) := by
    induction positions with
    | nil => rfl
    | cons head tail kept =>
        rw [Flatten.flatMap_cons, Map.map_append, kept]
        rfl
  rw [(faces face).boundaryOccurrences_eq, Map.map_append, mapped, Corner.faceEnumeration]
  have corners : (List.ofFn fun position : Fin 3 => (⟨face, position⟩ : Corner owner)) =
      (List.ofFn fun position : Fin 3 => position).map (fun position => (⟨face, position⟩ : Corner owner)) :=
    OfFn.Basic.map_ofFn.symm
  rw [corners, Flatten.flatMap_map]
  rfl

/-- Enumerate each side of each originally active area cell in its retained order. -/
@[expose] def cellSideWord (faces : ∀ face, FaceInputs (parameters face)) : List (AreaCell faces × Fin 4) :=
  (areaWord faces).flatMap (fun cell => [(cell, 0), (cell, 1), (cell, 2), (cell, 3)])

/-- Read both original cell sides of an internal corner pair in a singleton family. -/
@[expose] def internalCellSidePairs (faces : ∀ face, FaceInputs (parameters face))
    (single : ∀ face, (faces face).SingletonSides)
    {gluing : Gluing owner} (checked : Incidence gluing) :
    List ((AreaCell faces × Fin 4) × (AreaCell faces × Fin 4)) :=
  checked.internalCornerPairs.map
    (fun pair => (activeCellSide faces single pair.1, activeCellSide faces single pair.2))

/-- Read the actual physically collapsed cell sides in original face-major order. -/
@[expose] def collapsedCellSides (faces : ∀ face, FaceInputs (parameters face)) : List (AreaCell faces × Fin 4) :=
  (List.ofFn (fun face : Fin faceCount => face)).flatMap
    (fun face => (faces face).collapsedBoundary.map (fun side => (⟨face, side.1⟩, side.2)))

/-- Read the original internal cell-side pairs within each physical face, in face-major pair order. -/
@[expose] def localCellSidePairs (faces : ∀ face, FaceInputs (parameters face)) :
    List ((AreaCell faces × Fin 4) × (AreaCell faces × Fin 4)) :=
  (List.ofFn (fun face : Fin faceCount => face)).flatMap
    (fun face => (faces face).seamPairs.map (fun pair =>
      ((⟨face, pair.1.1⟩, pair.1.2), (⟨face, pair.2.1⟩, pair.2.2))))

/-- Group the original atlas cell-side word using its checked physical and corner incidence.

The output retains the atlas boundary word first, then collapsed sides,
pairs internal to the original physical faces, and finally both sides of
each atlas internal corner pair. Distinct occurrences of the same label
remain distinct. Every group comes from the original indexed witnesses.
-/
theorem cellSideWord_grouped_incidence (faces : ∀ face, FaceInputs (parameters face))
    {gluing : Gluing owner} (checked : Incidence gluing) :
    List.Perm (cellSideWord faces)
      ((((checked.boundaryCorners.flatMap (activeCellSides faces)) ++ collapsedCellSides faces) ++
          (localCellSidePairs faces).flatMap (fun pair => [pair.1, pair.2])) ++
        checked.internalCornerPairs.flatMap (fun pair =>
          activeCellSides faces pair.1 ++ activeCellSides faces pair.2)) := by
  let qualify (face : Fin faceCount) (side : Fin (faces face).cellCount × Fin 4) :
      AreaCell faces × Fin 4 := (⟨face, side.1⟩, side.2)
  let active := activeCellSides (owner := owner) faces
  let collapsed (face : Fin faceCount) := (faces face).collapsedBoundary.map (qualify face)
  let paired (face : Fin faceCount) := (faces face).seamPairs.map
    (fun pair => (qualify face pair.1, qualify face pair.2))
  let faceWord (face : Fin faceCount) :=
    (Family.SourceComparison.occurrences (faces face).meshCells (faces face).cellWord).map (qualify face)
  have map_pairs {A B : Type} (f : A → B) (word : List (A × A)) :
      (word.flatMap (fun pair => [pair.1, pair.2])).map f =
        (word.map (fun pair => (f pair.1, f pair.2))).flatMap (fun pair => [pair.1, pair.2]) := by
    induction word with
    | nil => rfl
    | cons pair rest retained => exact congrArg (fun rest => f pair.1 :: f pair.2 :: rest) retained
  have faceInventory (face : Fin faceCount) :
      List.Perm (faceWord face)
        ((List.ofFn (fun position : Fin 3 => active ⟨face, position⟩)).flatten ++
          (collapsed face ++ (paired face).flatMap (fun pair => [pair.1, pair.2]))) := by
    have sides := Permutation.map (qualify face) (faces face).boundary_incidence
    rw [Map.map_append, boundaryCellSides_face, map_pairs, Append.append_assoc] at sides
    have sequence : (List.ofFn (fun position : Fin 3 => active ⟨face, position⟩)).flatten =
        (Corner.faceEnumeration owner face).flatMap active := by
      rw [Flatten.flatMap_eq, Corner.faceEnumeration, OfFn.Basic.map_ofFn]
      rfl
    rw [sequence]
    exact sides
  have inventory : cellSideWord faces =
      (List.ofFn (fun face : Fin faceCount => face)).flatMap faceWord := by
    rw [cellSideWord, areaWord, Flatten.flatMap_assoc_direct]
    apply Flatten.flatMap_congr_direct
    intro face _
    rw [Flatten.flatMap_map]
    change _ = (Family.SourceComparison.occurrences (faces face).meshCells (faces face).cellWord).map (qualify face)
    unfold Family.SourceComparison.occurrences
    induction (faces face).cellWord with
    | nil => rfl
    | cons cell tail same =>
        exact congrArg (fun tail => (⟨face, cell⟩, 0) :: (⟨face, cell⟩, 1) ::
          (⟨face, cell⟩, 2) :: (⟨face, cell⟩, 3) :: tail) same
  have readback := checked.refine_occurrences faceWord active collapsed paired faceInventory
  rw [← inventory] at readback
  rw [Incidence.internalCornerPairs, Incidence.boundaryCorners,
    Flatten.flatMap_map, Flatten.flatMap_map]
  exact readback

/-- An original singleton atlas specializes the grouped cell-side incidence to its individual sides. -/
theorem cellSideWord_incidence (faces : ∀ face, FaceInputs (parameters face))
    (single : ∀ face, (faces face).SingletonSides)
    {gluing : Gluing owner} (checked : Incidence gluing) :
    List.Perm (cellSideWord faces)
      ((((checked.boundaryCorners.map (activeCellSide faces single)) ++ collapsedCellSides faces) ++
          (localCellSidePairs faces).flatMap (fun pair => [pair.1, pair.2])) ++
        (internalCellSidePairs faces single checked).flatMap (fun pair => [pair.1, pair.2])) := by
  have boundary (word : List (Corner owner)) :
      word.flatMap (activeCellSides faces) = word.map (activeCellSide faces single) := by
    induction word with
    | nil => rfl
    | cons corner tail kept =>
        change activeCellSides faces corner ++ tail.flatMap (activeCellSides faces) = _
        rw [activeCellSides_singleton faces single, kept]
        rfl
  have paired (word : List (Corner owner × Corner owner)) :
      word.flatMap (fun pair => activeCellSides faces pair.1 ++ activeCellSides faces pair.2) =
        (word.map fun pair => (activeCellSide faces single pair.1, activeCellSide faces single pair.2)).flatMap
          (fun pair => [pair.1, pair.2]) := by
    induction word with
    | nil => rfl
    | cons pair tail kept =>
        rw [Flatten.flatMap_cons, kept, activeCellSides_singleton faces single pair.1,
          activeCellSides_singleton faces single pair.2]
        rfl
  have original := cellSideWord_grouped_incidence faces checked
  rw [boundary, paired] at original
  exact original

end Faces

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Source

end
