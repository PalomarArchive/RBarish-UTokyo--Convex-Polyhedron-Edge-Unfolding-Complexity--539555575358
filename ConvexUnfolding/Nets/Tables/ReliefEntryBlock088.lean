module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 5632 through 5695
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨283,5,4,1,5,5⟩,.modular [(3,121613480311830085624489)]),
  (⟨283,6,4,1,5,5⟩,.modular [(3,121613480311830085624489)]),
  (⟨284,5,4,1,0,5⟩,.distance 10 1352297908527847442040831650981877601671290499196280371890396178971837639200801061060086819040994),
  (⟨284,6,4,1,0,5⟩,.distance 10 1352297908527847442040831650981877601671290499196280371890396178971837639200801061060086819040994),
  (⟨285,5,4,1,0,5⟩,.distance 4 9452633071735034434732436643348505674548030494640338982118361735757853928620811214047413552955197),
  (⟨285,6,4,1,0,5⟩,.distance 4 9452633071735034434732436643348505674548030494640338982118361735757853928620811214047413552955197),
  (⟨285,5,4,1,5,5⟩,.modular [(3,1444266196731693786690290)]),
  (⟨285,6,4,1,5,5⟩,.modular [(3,1444266196731693786690290)]),
  (⟨61,5,4,1,0,5⟩,.modular [(3,16337226440037746388991)]),
  (⟨61,6,4,1,0,5⟩,.modular [(3,16337226440037746388991)]),
  (⟨61,5,4,1,0,0⟩,.modular [(3,415097856996982663278591)]),
  (⟨61,6,4,1,0,0⟩,.modular [(3,415097856996982663278591)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 5632 64 5619541433613883093100193644525495447187298492083661896364598150777906143009343944031202258364456848222559414779968 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part088 (i : Nat) (lo : 5632≤i) (hi : i<5696) : CachedGap i :=
  block_sound 5632 64 5619541433613883093100193644525495447187298492083661896364598150777906143009343944031202258364456848222559414779968 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
