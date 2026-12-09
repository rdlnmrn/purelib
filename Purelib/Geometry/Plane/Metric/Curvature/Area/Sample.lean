module

public import Purelib.Geometry.Plane.Metric.Curvature.Area
import Purelib.Geometry.Rational.Box.Content
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Approximation.Rational.SquareRootBracket
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Retained physical curvature-area samples

An exact dependent tuple retains the actual physical box and admitted point,
original numeric curvature chain and root bracket, followed by the signed
reading, coordinate area and mesh span caches. Its bracket stage is data, so
all finite refinements have the same original integration-cell payload type.
No metric, chart or approximation process is replaced.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Rational.SquareRootBracket
open Purelib.Integration (IntegrationCell)

variable {metric : Field} {partials : Field.Expressions metric}
    (expressions : Connection.Expressions metric partials)

set_option genInjectivity false in
/-- Physical box together with its retained lower-corner point, coordinate content weight and mesh span caches. -/
structure BoxCorner where
  /-- The same original physical box. -/
  box : Box
  /-- The actual retained original sample point. -/
  point : Point Rational
  /-- The retained point is the lower corner of the same original physical box. -/
  point_eq : point.x = box.xLower ∧ point.y = box.yLower
  /-- The retained coordinate-area weight of the same physical box. -/
  weight : Rational
  /-- The saved physical weight is the original box content. -/
  weight_eq : weight = Box.Content.boxContent box
  /-- The retained physical mesh span. -/
  span : Rational
  /-- The saved span is the sum of the same original box side lengths. -/
  span_eq : span = box.widthX + box.widthY

set_option genInjectivity false in
/-- Original physical, numeric and scalar caches for one admitted lower-corner area observation.

The structure keeps the actual box and point, the same admitted original metric
chain, its actual bracket stage and bracket, and three separately retained
scalar readings. Every equation concerns those original supplied objects.
-/
structure Sample where
  /-- The original physical box, its lower corner, coordinate weight and mesh span caches. -/
  corner : BoxCorner
  /-- The retained point has the genuine admission of its same original metric. -/
  admitted : metric.Admitted corner.point
  /-- The same complete original numeric curvature chain. -/
  values : Values expressions corner.point admitted
  /-- The actual finite stage of the retained original root bracket. -/
  stage : Nat
  /-- The same original bracket indexed by its exact numeric metric and retained stage. -/
  bracket : Bracket values stage
  /-- The supplied signed curvature-area scalar cache. -/
  signed : Rational
  /-- The signed scalar cache comes from the exact original curvature and root bracket. -/
  signed_eq : signed = reading values bracket

set_option genInjectivity false in
/-- One retained child area sample paired with its exact cut-box identity. -/
structure Sample.ChildEntry (box : Box) where
  /-- The retained child area sample. -/
  sample : Sample expressions
  /-- The child sample's box matches its cut. -/
  box_eq : sample.corner.box = box

set_option genInjectivity false in
/-- One horizontal pair of child area samples for a fixed vertical half of a box split. -/
structure Sample.ChildRow (leftBox rightBox : Box) where
  /-- Left child sample and cut-box identity. -/
  left : Sample.ChildEntry expressions leftBox
  /-- Right child sample and cut-box identity. -/
  right : Sample.ChildEntry expressions rightBox

namespace Sample

variable {expressions}

/-- The same original physical box. -/
abbrev box (sample : Sample expressions) : Box := sample.corner.box

/-- The actual retained original sample point. -/
abbrev point (sample : Sample expressions) : Point Rational := sample.corner.point

/-- The retained point is the lower corner of the same original physical box. -/
theorem point_original (sample : Sample expressions) :
    sample.point.x = sample.box.xLower ∧ sample.point.y = sample.box.yLower :=
  sample.corner.point_eq

/-- The signed scalar cache comes from the exact original curvature and root bracket. -/
theorem signed_original (sample : Sample expressions) :
    sample.signed = reading sample.values sample.bracket :=
  sample.signed_eq

/-- The retained coordinate-area weight of the same physical box. -/
abbrev weight (sample : Sample expressions) : Rational := sample.corner.weight

/-- The saved physical weight is the original box content. -/
theorem weight_original (sample : Sample expressions) :
    sample.weight = Box.Content.boxContent sample.box :=
  sample.corner.weight_eq

/-- The retained physical mesh span. -/
abbrev span (sample : Sample expressions) : Rational := sample.corner.span

/-- The saved span is the sum of the same original box side lengths. -/
theorem span_original (sample : Sample expressions) :
    sample.span = sample.box.widthX + sample.box.widthY :=
  sample.corner.span_eq

/-- The actual retained point belongs to the same original physical box. -/
theorem point_contains (sample : Sample expressions) :
    sample.box.Contains ⟨sample.point.x, sample.point.y⟩ := by
  change sample.box.xLower ≤ sample.point.x ∧ sample.point.x ≤ sample.box.xUpper ∧
    sample.box.yLower ≤ sample.point.y ∧ sample.point.y ≤ sample.box.yUpper
  rewrite [sample.point_original.1, sample.point_original.2]
  exact ⟨le_rfl, sample.box.x_valid, le_rfl, sample.box.y_valid⟩

/-- The genuine original box gives nonnegative coordinate weight. -/
theorem weight_nonnegative (sample : Sample expressions) : 0 ≤ sample.weight :=
  sample.weight_original.symm ▸ Box.Content.boxContent_nonneg sample.box

/-- Both genuine side lengths give nonnegative saved span. -/
theorem span_nonnegative (sample : Sample expressions) : 0 ≤ sample.span := by
  rewrite [sample.span_original]
  exact (show (0 : Rational) = 0 + 0 by rfl).trans_le
    (Purelib.Data.Rat.Fraction.Order.Arithmetic.add_le_add_direct sample.box.widthX_nonneg sample.box.widthY_nonneg)

/-- Every actual horizontal displacement inside the same saved box is bounded by its retained physical span. -/
theorem horizontal_displacement_sq_le (sample : Sample expressions) (point : Point Rational)
    (inside : sample.box.Contains ⟨point.x, point.y⟩) :
    (point.x - sample.point.x) ^ 2 ≤ sample.span ^ 2 := by
  rewrite [sample.point_original.1]
  have lower := Arithmetic.sub_nonneg_direct inside.1
  have horizontal := Arithmetic.sub_le_sub_direct inside.2.1
    (Basic.le_refl sample.box.xLower)
  have total : sample.box.widthX ≤ sample.span := by
    rewrite [sample.span_original]
    exact (show sample.box.widthX = sample.box.widthX + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl sample.box.widthX) sample.box.widthY_nonneg)
  exact Arithmetic.pow_le_pow_direct lower (horizontal.trans total) 2

/-- Every actual vertical displacement inside the same saved box is bounded by its retained physical span. -/
theorem vertical_displacement_sq_le (sample : Sample expressions) (point : Point Rational)
    (inside : sample.box.Contains ⟨point.x, point.y⟩) :
    (point.y - sample.point.y) ^ 2 ≤ sample.span ^ 2 := by
  rewrite [sample.point_original.2]
  have lower := Arithmetic.sub_nonneg_direct inside.2.2.1
  have vertical := Arithmetic.sub_le_sub_direct inside.2.2.2
    (Basic.le_refl sample.box.yLower)
  have total : sample.box.widthY ≤ sample.span := by
    rewrite [sample.span_original]
    exact (show sample.box.widthY = 0 + sample.box.widthY by ring1).trans_le
      (Arithmetic.add_le_add_right_direct sample.box.widthX_nonneg sample.box.widthY)
  exact Arithmetic.pow_le_pow_direct lower (vertical.trans total) 2

/-- Adopt all supplied original objects and scalar caches without rebuilding any of them. -/
@[expose] def ofCaches (box : Box) (point : Point Rational)
    (point_original : point.x = box.xLower ∧ point.y = box.yLower) (admitted : metric.Admitted point)
    (values : Values expressions point admitted) (stage : Nat) (bracket : Bracket values stage)
    (signed weight span : Rational) (signed_original : signed = reading values bracket)
    (weight_original : weight = Box.Content.boxContent box) (span_original : span = box.widthX + box.widthY) :
    Sample expressions :=
  ⟨⟨box, point, point_original, weight, weight_original, span, span_original⟩,
    admitted, values, stage, bracket, signed, signed_original⟩

/-- Every supplied physical, numeric and scalar cache is retained by the adopting constructor. -/
theorem ofCaches_original (box : Box) (point : Point Rational)
    (point_original : point.x = box.xLower ∧ point.y = box.yLower) (admitted : metric.Admitted point)
    (values : Values expressions point admitted) (stage : Nat) (bracket : Bracket values stage)
    (signed weight span : Rational) (signed_original : signed = reading values bracket)
    (weight_original : weight = Box.Content.boxContent box) (span_original : span = box.widthX + box.widthY) :
    let saved := ofCaches box point point_original admitted values stage bracket signed weight span
      signed_original weight_original span_original
    saved.box = box ∧ saved.point = point ∧ saved.values = values ∧ saved.stage = stage ∧
      saved.bracket = bracket ∧ saved.signed = signed ∧ saved.weight = weight ∧ saved.span = span :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Adopt the original numeric chain and bracket, computing each finite scalar reading once. -/
@[expose] def ofValues (box : Box) (point : Point Rational)
    (point_original : point.x = box.xLower ∧ point.y = box.yLower) (admitted : metric.Admitted point)
    (values : Values expressions point admitted) (stage : Nat) (bracket : Bracket values stage) : Sample expressions :=
  let signed := reading values bracket
  let weight := Box.Content.boxContent box
  let span := box.widthX + box.widthY
  ofCaches box point point_original admitted values stage bracket signed weight span rfl rfl rfl

/-- Replace only the retained bracket and signed reading of the same original physical sample.

The actual point and complete numeric metric chain stay supplied unchanged.
The original coordinate weight and mesh span caches are reused literally;
only the new bracket and its genuine signed reading are stored.
-/
@[expose] def withBracket (sample : Sample expressions) (stage : Nat) (bracket : Bracket sample.values stage) :
    Sample expressions :=
  ofCaches sample.box sample.point sample.point_original sample.admitted sample.values stage bracket
    (reading sample.values bracket) sample.weight sample.span rfl sample.weight_original sample.span_original

/-- Changing the bracket retains every original physical and numeric cache with its exact index.

The same point makes the complete Values equality well typed. Weight and
span are the original stored scalars, independently of the new root stage.
-/
theorem withBracket_original (sample : Sample expressions) (stage : Nat) (bracket : Bracket sample.values stage) :
    let saved := sample.withBracket stage bracket
    saved.box = sample.box ∧ saved.point = sample.point ∧ saved.values = sample.values ∧
      saved.stage = stage ∧ saved.bracket = bracket ∧ saved.weight = sample.weight ∧ saved.span = sample.span :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Construct one original numeric chain and root bracket for the supplied actual point, then retain every reading.

The original expression banks and actual point are supplied. Each numeric
stage, the determinant target and the root bracket are built once; later
cell readers use the stored scalar and original cache projections.
-/
def ofExpressions (expressions : Connection.Expressions metric partials) (box : Box) (point : Point Rational)
    (point_original : point.x = box.xLower ∧ point.y = box.yLower) (admitted : metric.Admitted point)
    (stage : Nat) : Sample expressions :=
  let values := Values.ofExpressions expressions point admitted
  let bracket := KernelApproximation.sqrtBracket (target values) stage
  ofValues box point point_original admitted values stage bracket

/-- Construct an original integration cell from this same payload and already retained signed scalar.

The original sample object is the payload, so future bracket stages retain
the same payload type. The constructor reads the saved weight and signed
reading; it evaluates no metric, root bracket or scalar product again.
-/
def cell (sample : Sample expressions) (radius : Rational) (radiusNonnegative : 0 ≤ radius) :
    IntegrationCell (Sample expressions) :=
  cellOfReading sample.values sample.bracket sample.signed sample.signed_original sample sample.weight radius
    sample.weight_nonnegative radiusNonnegative

/-- The supplied reading cache gives the same original signed cell and all its range endpoints. -/
theorem cell_eq (sample : Sample expressions) (radius : Rational) (radiusNonnegative : 0 ≤ radius) :
    sample.cell radius radiusNonnegative =
      Area.cell sample.values sample.bracket sample sample.weight radius sample.weight_nonnegative
        radiusNonnegative := by
  rewrite [cell, cellOfReading_eq]
  rfl

/-- The actual cell oscillation is twice its supplied nonnegative radius. -/
theorem cell_oscillation (sample : Sample expressions) (radius : Rational) (nonnegative : 0 ≤ radius) :
    (sample.cell radius nonnegative).oscillation = 2 * radius := by
  rewrite [sample.cell_eq]
  exact Area.cell_oscillation sample.values sample.bracket sample sample.weight radius sample.weight_nonnegative
    nonnegative

/-- The cell carries the exact same original sample payload and physical coordinate weight. -/
theorem cell_original (sample : Sample expressions) (radius : Rational) (radiusNonnegative : 0 ≤ radius) :
    (sample.cell radius radiusNonnegative).item = sample ∧
      (sample.cell radius radiusNonnegative).weight = sample.weight := by
  rewrite [sample.cell_eq]
  exact Area.cell_original sample.values sample.bracket sample sample.weight radius sample.weight_nonnegative
    radiusNonnegative

set_option genInjectivity false in
/-- Four original physical child boxes and their actual retained area samples.

The structure retains the original cut cache and the four sample objects in the
same bottom-left, bottom-right, top-left, top-right order. Only exact box
provenance is an index; metric comparisons are derived separately.
-/
structure Children (parent : Sample expressions) where
  /-- The exact retained original physical cut and child-box cache. -/
  cuts : Rectangle.Partition.PreparedBoxPartitions.Children parent.box
  /-- Bottom row (bottom-left and bottom-right) child samples. -/
  bottom : ChildRow expressions (cuts.get false false) (cuts.get true false)
  /-- Top row (top-left and top-right) child samples. -/
  top : ChildRow expressions (cuts.get false true) (cuts.get true true)

namespace Children

open Purelib.Geometry.Rectangle.Partition

/-- Read one original child sample without evaluating its metric or bracket again. -/
@[expose] def get {parent : Sample expressions} (saved : Children parent) (xHigh yHigh : Bool) :
    Sample expressions :=
  match yHigh, xHigh with
  | false, false => saved.bottom.left.sample
  | false, true => saved.bottom.right.sample
  | true, false => saved.top.left.sample
  | true, true => saved.top.right.sample

/-- The actual selected child sample has the same original physical child box. -/
theorem box_original {parent : Sample expressions} (saved : Children parent) (xHigh yHigh : Bool) :
    (saved.get xHigh yHigh).box = PreparedBoxPartitions.child parent.box xHigh yHigh := by
  have original : (saved.get xHigh yHigh).box = saved.cuts.get xHigh yHigh := by
    cases xHigh <;> cases yHigh
    · exact saved.bottom.left.box_eq
    · exact saved.top.left.box_eq
    · exact saved.bottom.right.box_eq
    · exact saved.top.right.box_eq
  exact original.trans (saved.cuts.get_original xHigh yHigh)

/-- Adopt all four supplied child samples with their exact original physical child equations. -/
@[expose] def ofCaches (parent : Sample expressions) (cuts : PreparedBoxPartitions.Children parent.box)
    (lowerLeft lowerRight upperLeft upperRight : Sample expressions)
    (lowerLeft_original : lowerLeft.box = cuts.get false false)
    (lowerRight_original : lowerRight.box = cuts.get true false)
    (upperLeft_original : upperLeft.box = cuts.get false true)
    (upperRight_original : upperRight.box = cuts.get true true) : Children parent :=
  ⟨cuts, ⟨⟨lowerLeft, lowerLeft_original⟩, ⟨lowerRight, lowerRight_original⟩⟩,
    ⟨⟨upperLeft, upperLeft_original⟩, ⟨upperRight, upperRight_original⟩⟩⟩

/-- Construct the actual four child samples, retaining the parent's point and complete numeric chain in the first child.

The supplied original cuts are shared. Only the other three physical points
and numeric metric chains are computed; all four new brackets and scalar
readings are built once at the same supplied finite stage. The admission
function concerns the actual original physical child corners.
-/
def ofParent (parent : Sample expressions) (cuts : PreparedBoxPartitions.Children parent.box) (stage : Nat)
    (admitted : ∀ xHigh yHigh : Bool, metric.Admitted
      ⟨(cuts.get xHigh yHigh).xLower, (cuts.get xHigh yHigh).yLower⟩) : Children parent := by
  let lowerLeftBox := cuts.get false false
  let lowerRightBox := cuts.get true false
  let upperLeftBox := cuts.get false true
  let upperRightBox := cuts.get true true
  have lowerLeftPoint : parent.point.x = lowerLeftBox.xLower ∧ parent.point.y = lowerLeftBox.yLower := by
    rewrite [show lowerLeftBox = PreparedBoxPartitions.child parent.box false false from cuts.get_original _ _]
    exact parent.point_original
  let lowerLeftBracket := KernelApproximation.sqrtBracket (target parent.values) stage
  let lowerLeft := ofValues lowerLeftBox parent.point lowerLeftPoint parent.admitted parent.values stage
    lowerLeftBracket
  let lowerRightPoint : Point Rational := ⟨lowerRightBox.xLower, lowerRightBox.yLower⟩
  let upperLeftPoint : Point Rational := ⟨upperLeftBox.xLower, upperLeftBox.yLower⟩
  let upperRightPoint : Point Rational := ⟨upperRightBox.xLower, upperRightBox.yLower⟩
  let lowerRight := ofExpressions expressions lowerRightBox lowerRightPoint ⟨rfl, rfl⟩ (admitted true false) stage
  let upperLeft := ofExpressions expressions upperLeftBox upperLeftPoint ⟨rfl, rfl⟩ (admitted false true) stage
  let upperRight := ofExpressions expressions upperRightBox upperRightPoint ⟨rfl, rfl⟩ (admitted true true) stage
  exact ofCaches parent cuts lowerLeft lowerRight upperLeft upperRight rfl rfl rfl rfl

/-- Every actual computed child bracket has the same supplied finite stage. -/
theorem ofParent_stage (parent : Sample expressions) (cuts : PreparedBoxPartitions.Children parent.box) (stage : Nat)
    (admitted : ∀ xHigh yHigh : Bool, metric.Admitted
      ⟨(cuts.get xHigh yHigh).xLower, (cuts.get xHigh yHigh).yLower⟩) (xHigh yHigh : Bool) :
    ((ofParent parent cuts stage admitted).get xHigh yHigh).stage = stage := by
  cases xHigh <;> cases yHigh <;> rfl

/-- The first actual child of the computing constructor retains the original parent point and numeric chain. -/
theorem ofParent_first (parent : Sample expressions) (cuts : PreparedBoxPartitions.Children parent.box) (stage : Nat)
    (admitted : ∀ xHigh yHigh : Bool, metric.Admitted
      ⟨(cuts.get xHigh yHigh).xLower, (cuts.get xHigh yHigh).yLower⟩) :
    let saved := ofParent parent cuts stage admitted
    (saved.get false false).point = parent.point ∧ HEq (saved.get false false).values parent.values :=
  ⟨rfl, HEq.rfl⟩

/-- The four retained child occurrences in the original quadrant order. -/
@[expose] def samples {parent : Sample expressions} (saved : Children parent) : List (Sample expressions) :=
  [saved.get false false, saved.get true false, saved.get false true, saved.get true true]

/-- Each genuine child has one quarter of the actual original physical coordinate weight. -/
theorem weight_eq {parent : Sample expressions} (saved : Children parent) (xHigh yHigh : Bool) :
    (saved.get xHigh yHigh).weight = parent.weight / 4 := by
  rewrite [(saved.get xHigh yHigh).weight_original, saved.box_original,
    PreparedBoxPartitions.child_content, parent.weight_original]
  rfl

/-- Each genuine child has half of the actual original physical span. -/
theorem span_eq {parent : Sample expressions} (saved : Children parent) (xHigh yHigh : Bool) :
    (saved.get xHigh yHigh).span = parent.span / 2 := by
  rewrite [(saved.get xHigh yHigh).span_original, parent.span_original]
  change PreparedBoxPartitions.span (saved.get xHigh yHigh).box = PreparedBoxPartitions.span parent.box / 2
  rewrite [saved.box_original, PreparedBoxPartitions.child_span]
  rfl

end Children

end Sample

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area
