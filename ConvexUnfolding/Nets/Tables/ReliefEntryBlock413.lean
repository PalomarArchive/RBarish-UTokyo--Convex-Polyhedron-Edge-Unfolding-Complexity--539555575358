module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 26432 through 26495
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨1137,8,7,2,6,6⟩,.distance 4 990149170789297426219723938533712002345574987462015629803311963536),
  (⟨1137,9,7,2,6,6⟩,.distance 4 990149170789297426219723938533712002345574987462015629803311963536),
  (⟨1138,8,7,2,1,1⟩,.modular [(8,2841572136288939362842473)]),
  (⟨1138,9,7,2,1,1⟩,.modular [(4,52)]),
  (⟨1138,8,7,2,2,2⟩,.modular [(8,159546549476436327113062)]),
  (⟨1138,9,7,2,2,2⟩,.modular [(8,159546549476436327113062)]),
  (⟨1139,8,7,2,1,1⟩,.modular [(3,1217143543368816501817778)]),
  (⟨1139,9,7,2,1,1⟩,.modular [(3,1217143543368816501817778)]),
  (⟨1139,8,7,2,2,2⟩,.modular [(3,1379043294201217453972388)]),
  (⟨1139,9,7,2,2,2⟩,.modular [(3,1379043294201217453972388)]),
  (⟨1139,8,7,2,6,6⟩,.distance 4 1200911353823497876897802231475151649042040776666614167505579741351),
  (⟨1139,9,7,2,6,6⟩,.distance 4 1200911353823497876897802231475151649042040776666614167505579741351),
  (⟨1140,8,7,2,2,2⟩,.modular [(8,935501652370597638864509)]),
  (⟨1140,9,7,2,2,2⟩,.modular [(8,935501652370597638864509)])]
private def g1 : List (RowSpec × Method) := [
  (⟨1141,8,7,2,2,2⟩,.modular [(3,242866559203009778313636)]),
  (⟨1141,9,7,2,2,2⟩,.modular [(3,242866559203009778313636)]),
  (⟨1141,8,7,2,6,6⟩,.distance 4 476741915920105915735363936428313397476969737646301061649071999717),
  (⟨1141,9,7,2,6,6⟩,.distance 4 476741915920105915735363936428313397476969737646301061649071999717),
  (⟨1142,8,7,2,2,2⟩,.modular [(3,1312378452714561797582555)]),
  (⟨1142,9,7,2,2,2⟩,.modular [(3,1312378452714561797582555)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 26432 64 11873217361268940644013202493780796693109471136638011620538677378053485660617629076439271993175344935580776153227328 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part413 (i : Nat) (lo : 26432≤i) (hi : i<26496) : CachedGap i :=
  block_sound 26432 64 11873217361268940644013202493780796693109471136638011620538677378053485660617629076439271993175344935580776153227328 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
