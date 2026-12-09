module

public import Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Schedule
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Independent persistent schedules at operationally compared channels

Each original cursor executes its own finite schedule once and keeps its own
prefix and parser origin. A supplied bit law compares the retained output
channels; the two independently emitted raw words remain separate.
-/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Basic.ChannelCursor

open Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic (BitLaw)
open Purelib.Data.CCL.Transducer.Machine.Semantics.Basic (ExactCursor)

set_option genInjectivity false in
/-- One executed finite schedule on a channel cursor, retaining its source, requests, output and parser certificates. -/
structure ScheduleExecution (cursor : ChannelCursor) (schedule : List RequestStep) where
  /-- The entire original cursor and its existing prefix. -/
  source : ChannelCursor
  /-- The retained cursor is the supplied original input. -/
  source_eq : source = cursor
  /-- The actual finite schedule retained with its requested tolerances and bit counts. -/
  requests : List RequestStep
  /-- The retained schedule is the supplied original request. -/
  requests_eq : requests = schedule
  /-- The actually executed finite schedule output. -/
  output : ChannelCursor
  /-- The output consumes the original cursor and its actual schedule. -/
  output_eq : output = cursor.run schedule
  /-- The result extends its own original raw prefix. -/
  extends_prefix : cursor.cursor.machine.emitted.IsPrefix output.cursor.machine.emitted
  /-- The schedule adds exactly its original requested bit count. -/
  length_eq : output.cursor.machine.emitted.length =
    cursor.cursor.machine.emitted.length + scheduledBitCount schedule
  /-- The result retains exact parser semantics at its own original dependent state. -/
  exact : ExactCursor cursor.channel.name.process cursor.rootState output.cursor.machine

constructive_injectivity ScheduleExecution

set_option genInjectivity false in
/-- Two cached independent schedule outputs, with their original bit law, prefix growth and exact parser origins. -/
structure ScheduleComparison (left right : ChannelCursor) (leftSchedule rightSchedule : List RequestStep) where
  /-- The first retained cursor schedule execution and its prefix and parser certificates. -/
  leftExecution : ScheduleExecution left leftSchedule
  /-- The second retained cursor schedule execution and its prefix and parser certificates. -/
  rightExecution : ScheduleExecution right rightSchedule
  /-- The supplied operational law between these same original cursor channels. -/
  originalLaw : BitLaw left.channel right.channel
  /-- The comparison of the two actual output channels. -/
  law : BitLaw leftExecution.output.channel rightExecution.output.channel

constructive_injectivity ScheduleComparison

/-- Execute both original finite schedules once and retain their law, independent prefixes and parser certificates. -/
@[noinline, nospecialize] def compareSchedules (left right : ChannelCursor)
    (law : BitLaw left.channel right.channel) (leftSchedule rightSchedule : List RequestStep) :
    ScheduleComparison left right leftSchedule rightSchedule := by
  let outputLeft := left.run leftSchedule
  let outputRight := right.run rightSchedule
  have compared := law.equivalent
  rewrite [← left.run_channel leftSchedule, ← right.run_channel rightSchedule] at compared
  exact
    { leftExecution :=
        { source := left
          source_eq := rfl
          requests := leftSchedule
          requests_eq := rfl
          output := outputLeft
          output_eq := rfl
          extends_prefix := left.run_word_extends leftSchedule
          length_eq := left.run_word_length leftSchedule
          exact := left.run_exact leftSchedule }
      rightExecution :=
        { source := right
          source_eq := rfl
          requests := rightSchedule
          requests_eq := rfl
          output := outputRight
          output_eq := rfl
          extends_prefix := right.run_word_extends rightSchedule
          length_eq := right.run_word_length rightSchedule
          exact := right.run_exact rightSchedule }
      originalLaw := law
      law := BitLaw.ofEquivalent compared }

end Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Basic.ChannelCursor

end
