module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 4992 through 5055
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨257,5,4,1,5,5⟩,.modular [(3,1046784816063021424622854)]),
  (⟨257,6,4,1,5,5⟩,.modular [(3,1046784816063021424622854)]),
  (⟨258,5,4,1,0,5⟩,.distance 10 10782145454123380751912447547171337326348683955919232574164094530438718030039069650297407632272548),
  (⟨258,6,4,1,0,5⟩,.distance 10 10782145454123380751912447547171337326348683955919232574164094530438718030039069650297407632272548),
  (⟨258,5,4,1,5,5⟩,.modular [(3,523713523698372321348378)]),
  (⟨258,6,4,1,5,5⟩,.modular [(3,523713523698372321348378)]),
  (⟨259,5,4,1,0,5⟩,.distance 10 5768650866675411697851256996140302870392644830687105967832850102479534134247202717270429449606069),
  (⟨259,6,4,1,0,5⟩,.distance 10 5768650866675411697851256996140302870392644830687105967832850102479534134247202717270429449606069),
  (⟨259,5,4,1,5,5⟩,.modular [(3,472219471151075928230095)]),
  (⟨259,6,4,1,5,5⟩,.modular [(3,472219471151075928230095)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 4992 64 5619236048521215106220014509992483135881146635035801580274676367871104147889405798252217403529966898828685900775488 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part078 (i : Nat) (lo : 4992≤i) (hi : i<5056) : CachedGap i :=
  block_sound 4992 64 5619236048521215106220014509992483135881146635035801580274676367871104147889405798252217403529966898828685900775488 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
