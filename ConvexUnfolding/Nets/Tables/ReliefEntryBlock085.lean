module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 5440 through 5503
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨275,5,4,1,5,5⟩,.modular [(3,2856484995207936852749908)]),
  (⟨275,6,4,1,5,5⟩,.modular [(3,2856484995207936852749908)]),
  (⟨276,5,4,1,0,5⟩,.distance 10 1439647618845472248377065273853610351648064281846736835820946494020321243466868832064553280323055),
  (⟨276,6,4,1,0,5⟩,.distance 10 1439647618845472248377065273853610351648064281846736835820946494020321243466868832064553280323055),
  (⟨276,5,4,1,5,5⟩,.modular [(3,381780409463017660102599)]),
  (⟨276,6,4,1,5,5⟩,.modular [(3,381780409463017660102599)]),
  (⟨277,5,4,1,0,5⟩,.distance 10 3391296686021120457876517643340848657312578281825638345842554632426833984125331425526204696077922),
  (⟨277,6,4,1,0,5⟩,.distance 10 3391296686021120457876517643340848657312578281825638345842554632426833984125331425526204696077922),
  (⟨277,5,4,1,5,5⟩,.modular [(3,2831374628287183281927990)]),
  (⟨277,6,4,1,5,5⟩,.modular [(3,2831374628287183281927990)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 5440 64 5619236048521215106220014509992483135881146635035801580274676367871104147889405798252214888350204541239602771656768 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part085 (i : Nat) (lo : 5440≤i) (hi : i<5504) : CachedGap i :=
  block_sound 5440 64 5619236048521215106220014509992483135881146635035801580274676367871104147889405798252214888350204541239602771656768 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
