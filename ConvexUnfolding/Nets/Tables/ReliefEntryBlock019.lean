module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1216 through 1279
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨577,20,31,5,4,5⟩,.modular [(3,1343930906267877951214)]),
  (⟨577,21,31,5,4,5⟩,.modular [(4,6578623959282076013437952)]),
  (⟨577,32,19,5,4,5⟩,.modular [(4,6578623959282076013437952)]),
  (⟨577,33,19,5,4,5⟩,.modular [(3,1343930906267877951214)]),
  (⟨578,20,31,5,4,5⟩,.modular [(8,289378557674284845107712)]),
  (⟨578,21,31,5,4,5⟩,.modular [(4,29392464859275065630131141)]),
  (⟨578,32,19,5,4,5⟩,.modular [(6,4837727997264215976794689)]),
  (⟨578,33,19,5,4,5⟩,.modular [(8,289378557674284845107712)]),
  (⟨579,20,31,5,4,5⟩,.modular [(8,216872025444912696891680)]),
  (⟨579,21,31,5,4,5⟩,.modular [(4,20811544510417060469858363)]),
  (⟨579,32,19,5,4,5⟩,.modular [(4,20811544510417060469858363)]),
  (⟨579,33,19,5,4,5⟩,.modular [(8,216872025444912696891680)])]
private def g1 : List (RowSpec × Method) := [
  (⟨580,20,31,5,4,5⟩,.modular [(8,128814243005960938817013)]),
  (⟨580,21,31,5,4,5⟩,.modular [(4,15219896246474969685578196)]),
  (⟨580,32,19,5,4,5⟩,.modular [(4,15219896246474969685578196)]),
  (⟨580,33,19,5,4,5⟩,.modular [(8,128814243005960938817013)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1216 64 9371807992668543832029661888117887727179399124881403447998836251010251791246264003848729321278497524340050677203008 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part019 (i : Nat) (lo : 1216≤i) (hi : i<1280) : CachedGap i :=
  block_sound 1216 64 9371807992668543832029661888117887727179399124881403447998836251010251791246264003848729321278497524340050677203008 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
