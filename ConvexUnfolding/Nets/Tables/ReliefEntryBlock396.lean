module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 25344 through 25407
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨1109,257,255,78,6,6⟩,.distance 4 653225184582892882572897827388191699430303352034020889198112209051),
  (⟨1109,256,255,78,6,6⟩,.modular []),
  (⟨1110,256,255,78,6,6⟩,.modular []),
  (⟨1110,257,255,78,6,6⟩,.distance 4 425957175478079051563873732699638986153127497171590078728853287821),
  (⟨1111,256,255,78,6,6⟩,.modular []),
  (⟨1111,257,255,78,6,6⟩,.distance 4 363062765152941776415446375009019700007996439285030240764701166941),
  (⟨1112,256,255,78,6,6⟩,.modular []),
  (⟨1112,257,255,78,6,6⟩,.distance 4 383729146599880464068799421949069801958275483251996820733640554637),
  (⟨1113,256,255,78,6,6⟩,.modular []),
  (⟨1113,257,255,78,6,6⟩,.distance 4 48489063036737383768534672687118865785997493647279029225479518551)]
private def g1 : List (RowSpec × Method) := [
  (⟨1114,256,255,78,6,6⟩,.modular []),
  (⟨1114,257,255,78,6,6⟩,.distance 4 767521018588759266249968436837425087955709541477324682538865901472),
  (⟨1115,256,255,78,6,6⟩,.modular []),
  (⟨1116,256,255,78,6,6⟩,.modular []),
  (⟨1116,257,255,78,6,6⟩,.distance 4 724158390089528850256766600267764364791056664647338619048169170500)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 25344 64 8140194686727650580995634216796209520887567372942737856756319156442636463587527266955778398802831809367784959508544 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part396 (i : Nat) (lo : 25344≤i) (hi : i<25408) : CachedGap i :=
  block_sound 25344 64 8140194686727650580995634216796209520887567372942737856756319156442636463587527266955778398802831809367784959508544 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
