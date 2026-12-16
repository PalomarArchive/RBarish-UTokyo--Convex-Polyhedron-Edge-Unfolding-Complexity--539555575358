module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1280 through 1343
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨580,32,19,5,4,5⟩,.modular [(4,15219896246474969685578196)]),
  (⟨580,33,19,5,4,5⟩,.modular [(8,128814243005960938817013)]),
  (⟨581,20,31,5,4,5⟩,.modular [(8,76041240955316906449448)]),
  (⟨581,21,31,5,4,5⟩,.modular [(4,28780465477245704118092520)]),
  (⟨581,32,19,5,4,5⟩,.modular [(6,4201540841263562134430075)]),
  (⟨581,33,19,5,4,5⟩,.modular [(8,76041240955316906449448)]),
  (⟨582,20,31,5,4,5⟩,.modular [(3,72449219685859547993709)]),
  (⟨582,21,31,5,4,5⟩,.modular [(4,2102063176923452242172083)]),
  (⟨582,32,19,5,4,5⟩,.modular [(4,2102063176923452242172083)]),
  (⟨582,33,19,5,4,5⟩,.modular [(3,72449219685859547993709)]),
  (⟨583,20,31,5,4,5⟩,.modular [(8,485474844008096562386664)]),
  (⟨583,21,31,5,4,5⟩,.modular [(4,1402169094361006853423663)]),
  (⟨583,32,19,5,4,5⟩,.modular [(4,1402169094361006853423663)]),
  (⟨583,33,19,5,4,5⟩,.modular [(8,485474844008096562386664)])]
private def g1 : List (RowSpec × Method) := [
  (⟨584,20,31,5,4,5⟩,.modular [(8,145554021645076534357544)]),
  (⟨584,21,31,5,4,5⟩,.modular [(4,11055559909370813184337067)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1280 64 9371807992668543832029661888117887727179628871090207646799279844222597778464831054524414608750207120123454009114688 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part020 (i : Nat) (lo : 1280≤i) (hi : i<1344) : CachedGap i :=
  block_sound 1280 64 9371807992668543832029661888117887727179628871090207646799279844222597778464831054524414608750207120123454009114688 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
