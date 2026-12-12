module

public import Purelib.Roots.SquareRoot.Grid.Walk
import Purelib.Curves.Hyperelliptic.Paths.OwnerLoopMonodromy
import Purelib.Roots.Continuation.RootPathTransport
import Purelib.Polynomial.Geometry.Grid.Winding
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Roots.Continuation

/-! # A retained rooted path determines the matching grid-walk endpoint

The given path keeps both actual frame occurrences. An equal-winding grid
walk has the same endpoint sheet because its cached reverse closes that
same rooted path with zero winding. This is root incidence, not homology
or equality of numerical primitive readings.
-/

public section

namespace Purelib.Roots.SquareRoot.Grid.EdgeBank.RootEdgeBank

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Polynomial.Geometry.Grid.FromStates (ContainsVertex)
open Purelib.Polynomial.Geometry.Grid.Walks (Walk)
open Purelib.Polynomial.Winding.Polygon.Basic (chainRaw)
open Purelib.Curves.Hyperelliptic.Paths.OwnerLoopMonodromy (WindingOneLoop)
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearPath (rawWinding)

variable {polynomial : CoefficientPolynomial} {ambient : Box} {grid : ClearGrid polynomial ambient}
variable {frames : RootFrames grid} {start finish : Canonical}

/-- The actual endpoint of a given rooted path is the target of the same-winding retained grid walk.

Only the supplied path and the original cached edge-bank maps are used.
The reverse bank trace occurs in erased proof evidence; no query, frame,
edge preparation or root selection is executed by this equality.
-/
theorem target_eq_of_ownerPath (bank : RootEdgeBank frames) (reference : WindingOneLoop polynomial start)
    (walk : Walk grid start finish) (first : ContainsVertex grid start) (last : ContainsVertex grid finish)
    (source targetSheet : Fin 2)
    (path : OwnerPath polynomial start ((frames.frameAt start first).owners source)
      finish ((frames.frameAt finish last).owners targetSheet))
    (winding : chainRaw polynomial start path.vertices = rawWinding walk.path) :
    target bank walk source = targetSheet := by
  let backward := trace bank walk.reverse last first targetSheet
  let loop := path.append backward
  have even : chainRaw polynomial start loop.vertices = 8 * (0 : Int) := by
    change chainRaw polynomial start (path.append backward).vertices = 8 * (0 : Int)
    rewrite [RootPathTransport.OwnerPath.append_winding, trace_winding,
      Polynomial.Geometry.Grid.Winding.Walk.reverse_winding, winding]
    omega0
  let equivalent := OwnerLoopMonodromy.OwnerPath.rootEquivalent_of_even_with_reference reference loop 0 even
  have returned : target bank walk.reverse targetSheet = source :=
    (frames.frameAt start first).distinguish _ _ equivalent
  exact (congrArg (target bank walk) returned).symm.trans
    (target_reverse_right_anchored bank reference first walk targetSheet)

end Purelib.Roots.SquareRoot.Grid.EdgeBank.RootEdgeBank

end
