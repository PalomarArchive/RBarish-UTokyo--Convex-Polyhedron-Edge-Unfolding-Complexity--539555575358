module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1152 through 1215
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨574,20,31,5,4,5⟩,.modular [(8,74813237536001386121654)]),
  (⟨574,21,31,5,4,5⟩,.modular [(4,25730112533872455841002778)]),
  (⟨574,32,19,5,4,5⟩,.modular [(4,25730112533872455841002778)]),
  (⟨574,33,19,5,4,5⟩,.modular [(8,74813237536001386121654)]),
  (⟨575,20,31,5,4,5⟩,.modular [(8,174626714275547615290386)]),
  (⟨575,21,31,5,4,5⟩,.modular [(4,2416745340857159353686526)]),
  (⟨575,32,19,5,4,5⟩,.modular [(6,14597310755696689449115393)]),
  (⟨575,33,19,5,4,5⟩,.modular [(8,174626714275547615290386)]),
  (⟨576,20,31,5,4,5⟩,.modular [(8,127249342041953590862005)]),
  (⟨576,21,31,5,4,5⟩,.modular [(4,1568046493852229632230165)]),
  (⟨576,32,19,5,4,5⟩,.modular [(6,14249669516872671269934994)]),
  (⟨576,33,19,5,4,5⟩,.modular [(8,127249342041953590862005)])]
private def g1 : List (RowSpec × Method) := [
  (⟨577,20,31,5,4,5⟩,.modular [(3,1343930906267877951214)]),
  (⟨577,21,31,5,4,5⟩,.modular [(4,6578623959282076013437952)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1152 64 8120950653100465126877946329383169828605668894250034736705683228226674687206378885201978092083816586504933149507648 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part018 (i : Nat) (lo : 1152≤i) (hi : i<1216) : CachedGap i :=
  block_sound 1152 64 8120950653100465126877946329383169828605668894250034736705683228226674687206378885201978092083816586504933149507648 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
