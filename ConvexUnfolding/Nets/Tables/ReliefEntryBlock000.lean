module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefRecordCertified
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 0 through 63
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨5,20,31,5,4,5⟩,.modular [(7,1)]),
  (⟨5,21,31,5,4,5⟩,.modular [(7,1)]),
  (⟨5,32,19,5,4,5⟩,.modular [(4,36517405288654285395254406)]),
  (⟨5,33,19,5,4,5⟩,.modular [(7,1)]),
  (⟨286,20,31,5,4,5⟩,.modular [(5,857947355855543285276161)]),
  (⟨286,21,31,5,4,5⟩,.modular [(4,6)]),
  (⟨286,32,19,5,4,5⟩,.modular [(4,36517405288654285395254406)]),
  (⟨286,33,19,5,4,5⟩,.modular [(5,857947355855543285276161)]),
  (⟨194,20,31,5,4,5⟩,.modular [(12,114466498181631640783460)]),
  (⟨194,21,31,5,4,5⟩,.modular [(12,114466498181631640783460)]),
  (⟨194,32,19,5,4,5⟩,.modular [(12,114466498181631640783460)]),
  (⟨194,33,19,5,4,5⟩,.modular [(12,114466498181631640783460)])]
private def g1 : List (RowSpec × Method) := [
  (⟨348,20,31,5,4,5⟩,.distance 4 13279963130449319820738509128676398789683950165974400456882634685899382566338519897),
  (⟨348,21,31,5,4,5⟩,.distance 4 13279963130449319820738509128676398789683950165974400456882634685899382566338519897)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 0 64 8120950727657368072585465115961416183704217361653958199801888096661109404945957629255338795142581261986196766326848 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part000 (i : Nat) (lo : 0≤i) (hi : i<64) : EntryGap i := by
  apply RecordCache.entry_gap i (by change i<32174; omega)
  exact block_sound 0 64 8120950727657368072585465115961416183704217361653958199801888096661109404945957629255338795142581261986196766326848 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
